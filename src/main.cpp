#include <windows.h>
#include <intrin.h>
#include <MinHook.h>
#include <array>
#include <atomic>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

namespace {
using U=std::uint64_t;
using D=std::uint32_t;
constexpr D runtime=0x010B0F00;
constexpr U lookupRead=0xC82BB8, playerReturn=0xDA3483, combatCall=0x86D0BA;
constexpr U unknown=~U{0};
constexpr unsigned capacity=32;
struct Interface {
    D f4seVersion,runtimeVersion,editorVersion,isEditor;
    void* (*query)(D);
    D (*handle)();
    D (*releaseIndex)();
};
struct Message { const char* sender; D type,dataLen; void* data; };
struct Messaging { D version; bool (*listen)(D,const char*,void(*)(Message*)); };
struct VersionData {
    D dataVersion,pluginVersion;
    char name[256],author[256];
    D addressIndependence,structureIndependence,compatibleVersions[16];
    D seVersionRequired,reservedNonBreaking,reservedBreaking;
    unsigned char reserved[512];
};

using Lookup=void* (*)(void*,D);
Lookup original{};
U imageBase{}, entry{};
FILE* output{};
SRWLOCK lock=SRWLOCK_INIT;
std::atomic<bool> active{false}, installed{false};
std::atomic<U> epoch{1}, calls{}, dropped{};
D pollMs=200,maxEvents=50000,weaponFilter=0;
bool pollEnabled=true;
std::array<D,16> actorIDs{0x4800D157,0x0600CC9C,0x0600CC9D,0x0600CC9E,0x0600CC9F,0x0600CCA0,0x0600CCA1};
unsigned actorCount=7;
U written{};

bool ptr(U p,unsigned alignment=8) { return p>=0x10000 && p<0x0000800000000000ULL && !(p&(alignment-1)); }
template<class T> bool read(U a,T& v) {
    SIZE_T n{};
    return ptr(a,1) && ReadProcessMemory(GetCurrentProcess(),reinterpret_cast<LPCVOID>(a),&v,sizeof(v),&n) && n==sizeof(v);
}
template<class T> T get(U a,T fallback={}) { T v{}; return read(a,v)?v:fallback; }
bool imageAddress(U a) {
    MEMORY_BASIC_INFORMATION m{};
    return ptr(a,1) && VirtualQuery(reinterpret_cast<LPCVOID>(a),&m,sizeof(m)) && m.State==MEM_COMMIT && m.Type==MEM_IMAGE;
}
void location(U a,char* out,size_t cap) {
    MEMORY_BASIC_INFORMATION m{};
    if (ptr(a,1) && VirtualQuery(reinterpret_cast<LPCVOID>(a),&m,sizeof(m)) && m.Type==MEM_IMAGE) {
        char path[MAX_PATH]{};
        if (GetModuleFileNameA(static_cast<HMODULE>(m.AllocationBase),path,MAX_PATH)) {
            const char* p=std::strrchr(path,'\\');
            std::snprintf(out,cap,"%s+%llX",p?p+1:path,static_cast<unsigned long long>(a-reinterpret_cast<U>(m.AllocationBase)));
            return;
        }
    }
    std::snprintf(out,cap,"0x%llX",static_cast<unsigned long long>(a));
}
void typeName(U vt,char* out,size_t cap) {
    out[0]=0;
    MEMORY_BASIC_INFORMATION m{};
    if (!imageAddress(vt) || !VirtualQuery(reinterpret_cast<LPCVOID>(vt),&m,sizeof(m))) return;
    U col=get<U>(vt-8);
    D sig{},type{};
    if (!ptr(col) || !read(col,sig) || sig!=1 || !read(col+12,type)) return;
    U base=reinterpret_cast<U>(m.AllocationBase);
    for (size_t i=0;i+1<cap;++i) {
        char c{};
        if (!read(base+type+16+i,c) || !c) {out[i]=0;return;}
        if (c<32 || c>126) {out[0]=0;return;}
        out[i]=c;
    }
    out[cap-1]=0;
}
bool actorMatches(U a,D id) {
    return ptr(a) && get<D>(a+0x14)==id && get<unsigned char>(a+0x1A)==0x41;
}
bool selected(D id) {
    for (unsigned i=0;i<actorCount;++i) if (actorIDs[i]==id) return true;
    return false;
}

enum class Status : unsigned { unavailable, absent, found };
struct Node {
    U address{},vt{unknown},refs{unknown};
    bool readable{};
    std::array<unsigned char,32> bytes{};
    bool operator==(const Node& n) const {
        return address==n.address && vt==n.vt && refs==n.refs && readable==n.readable;
    }
};
Node nodeAt(U a) {
    Node n{}; n.address=a;
    if (!ptr(a)) return n;
    n.readable=read(a,n.bytes);
    if (n.readable) {
        D refs{};
        std::memcpy(&n.vt,n.bytes.data(),8);
        std::memcpy(&refs,n.bytes.data()+8,4);
        n.refs=refs;
    }
    return n;
}
const char* classification(const Node& n) {
    if (!n.address) return "null";
    if (!n.readable) return "unreadable";
    if (!imageAddress(n.vt)) return "vtable-not-in-image";
    if (!n.refs) return "refcount-zero";
    if (n.refs>1000000) return "refcount-suspicious";
    return "header-plausible";
}
struct Snapshot {
    Status status{Status::unavailable};
    U actor{},process{},middle{},array{},item{},data{},cache{},biped{};
    D id{},slot{},weapon{};
    Node node{};
    bool operator==(const Snapshot&) const = default;
};
Snapshot observe(U a,D id,D slot) {
    Snapshot s{};s.actor=a;s.id=id;s.slot=slot;
    if (!actorMatches(a,id)) return s;
    U p{},m{},arr{};D count{};
    if (!read(a+0x300,p) || !ptr(p) || !read(p+8,m) || !ptr(m) ||
        !read(m+0x288,arr) || !read(m+0x298,count) || count>64 || (count && !ptr(arr))) return s;
    U chosen{},form{},data{};D wid{};
    for (D i=0;i<count;++i) {
        U e=arr+U(i)*0x28,f{},d{};D index{};
        if (!read(e,f) || !read(e+0x18,index) || !read(e+0x20,d)) return s;
        if (index!=slot || !ptr(f) || get<unsigned char>(f+0x1A)!=0x2B) continue;
        D w=get<D>(f+0x14);
        if (!w || (weaponFilter && w!=weaponFilter)) continue;
        if (!ptr(d) || chosen) return s;
        chosen=e;form=f;data=d;wid=w;
    }
    if (!actorMatches(a,id) || get<U>(a+0x300)!=p || get<U>(p+8)!=m ||
        get<U>(m+0x288)!=arr || get<D>(m+0x298)!=count) return s;
    s.process=p;s.middle=m;s.array=arr;s.biped=get<U>(a+0x428);
    if (!chosen) {s.status=Status::absent;return s;}
    U value{};
    if (!imageAddress(get<U>(data)) || !read(data+0x30,value)) return s;
    Node n=nodeAt(value);
    if (get<U>(chosen)!=form || get<U>(chosen+0x20)!=data || get<D>(chosen+0x18)!=slot ||
        get<U>(data+0x30,unknown)!=value || get<U>(a+0x300)!=p ||
        get<U>(p+8)!=m || get<U>(m+0x288)!=arr || get<D>(m+0x298)!=count || !actorMatches(a,id)) return s;
    s.status=Status::found;s.item=form;s.data=data;s.cache=data+0x30;s.weapon=wid;s.node=n;
    return s;
}
struct Record { bool used{}; U epoch{}; Snapshot last{}; U returned{unknown}; };
std::array<Record,capacity> records{};
const char* statusName(Status s) {
    switch(s) {case Status::found:return "found";case Status::absent:return "absent";default:return "unavailable";}
}
void printNode(const Node& n) {
    char type[128]{},where[320]{};
    typeName(n.vt,type,sizeof(type));location(n.vt,where,sizeof(where));
    std::fprintf(output," node=%016llX vt=%016llX refs=%llu class=%s vtable_location=%s type=%s",
        n.address,n.vt,n.refs,classification(n),where,type);
    if (n.readable) {
        std::fputs(" header32=",output);
        for (auto b:n.bytes) std::fprintf(output,"%02X",unsigned(b));
    }
}
const char* transition(const Snapshot& a,const Snapshot& b) {
    if (a.status!=b.status) return "STATUS_CHANGE";
    if (a.actor!=b.actor || a.data!=b.data || a.cache!=b.cache || a.weapon!=b.weapon) return "EQUIP_STORAGE_CHANGE";
    if (a.node.address!=b.node.address) return "CACHE_POINTER_CHANGE";
    if (a.node.vt!=b.node.vt || a.node.readable!=b.node.readable) return "NODE_HEADER_CHANGE";
    if (a.node.refs!=b.node.refs) return "REFCOUNT_SAMPLE_CHANGE";
    if (a.biped!=b.biped) return "BIPED_SAMPLE_CHANGE";
    return "OTHER_SAMPLE_CHANGE";
}
void logEvent(const char* event,const char* phase,const Snapshot& s,U ret,U caller,U ep) {
    if (!output || written>=maxEvents) return;
    ++written;
    char where[320]{};location(caller,where,sizeof(where));
    std::fprintf(output,"tick=%llu epoch=%llu tid=%lu event=%s phase=%s actor=%08lX actorPtr=%016llX slot=%lu weapon=%08lX status=%s process=%016llX middle=%016llX array=%016llX data=%016llX cache=%016llX biped=%016llX returned=%016llX reader=%s writer=UNKNOWN",
        GetTickCount64(),ep,static_cast<unsigned long>(GetCurrentThreadId()),event,phase,
        static_cast<unsigned long>(s.id),s.actor,static_cast<unsigned long>(s.slot),static_cast<unsigned long>(s.weapon),
        statusName(s.status),s.process,s.middle,s.array,s.data,s.cache,s.biped,ret,caller?where:"none");
    printNode(s.node);std::fputc('\n',output);
    if (caller && std::strcmp(event,"REFCOUNT_SAMPLE_CHANGE")!=0) {
        void* frames[12]{};
        USHORT n=CaptureStackBackTrace(1,12,frames,nullptr);
        for (USHORT i=0;i<n;++i) {location(reinterpret_cast<U>(frames[i]),where,sizeof(where));std::fprintf(output,"  reader_stack[%u]=%s\n",unsigned(i),where);}
    }
    std::fflush(output);
}
Record* findRecord(const Snapshot& s,U ep,bool create) {
    Record* empty{};
    for(auto& r:records) {
        if(r.used && r.epoch==ep && r.last.id==s.id && r.last.slot==s.slot) return &r;
        if(!r.used && !empty) empty=&r;
    }
    if(create && empty) {empty->used=true;empty->epoch=ep;return empty;}
    return nullptr;
}
void submit(const Snapshot& s,const char* phase,U ret,U caller,U ep,bool create) {
    if(!TryAcquireSRWLockExclusive(&lock)) {++dropped;return;}
    if(!active.load() || ep!=epoch.load()) {ReleaseSRWLockExclusive(&lock);return;}
    auto* r=findRecord(s,ep,create);
    if(!r) {++dropped;ReleaseSRWLockExclusive(&lock);return;}
    bool first=r->last.id==0;
    if(!first && !create && r->last.actor!=s.actor) {ReleaseSRWLockExclusive(&lock);return;}
    if(first || !(r->last==s) || (ret!=unknown && ret!=r->returned)) {
        const char* event=first?"DISCOVER":(!(r->last==s)?transition(r->last,s):"LOOKUP_RETURN_CHANGE");
        logEvent(event,phase,s,ret,caller,ep);
        r->last=s;
        if(ret!=unknown) r->returned=ret;
    }
    ReleaseSRWLockExclusive(&lock);
}
void* hook(void* self,D slot) {
    if(!active.load(std::memory_order_relaxed)) return original(self,slot);
    U a=reinterpret_cast<U>(self);
    D id=get<D>(a+0x14);
    if(!selected(id) || !actorMatches(a,id) || slot>64) return original(self,slot);
    U ep=epoch.load();U caller=reinterpret_cast<U>(_ReturnAddress());
    ++calls;
    Snapshot before=observe(a,id,slot);
    submit(before,"before",unknown,caller,ep,true);
    void* result=original(self,slot);
    Snapshot after=observe(a,id,slot);
    submit(after,"after",reinterpret_cast<U>(result),caller,ep,true);
    return result;
}
void printSite(const char* name,U a) {
    std::array<unsigned char,16> b{};
    std::fprintf(output,"SITE %s rva=%llX bytes=",name,a-imageBase);
    if(read(a,b)) for(auto v:b) std::fprintf(output,"%02X",unsigned(v));
    else std::fputs("unreadable",output);
    char where[320]{};
    if(b[0]==0xE9 || b[0]==0xE8) {
        std::int32_t rel{};std::memcpy(&rel,b.data()+1,4);
        location(a+5+rel,where,sizeof(where));std::fprintf(output," direct_target=%s",where);
    } else if(b[0]==0xFF && b[1]==0x25) {
        std::int32_t rel{};std::memcpy(&rel,b.data()+2,4);
        location(get<U>(a+6+rel),where,sizeof(where));std::fprintf(output," indirect_target=%s",where);
    }
    std::fputc('\n',output);std::fflush(output);
}
bool resolveEntry() {
    constexpr unsigned char expected[]{0x48,0x8B,0x78,0x30,0x48,0x85,0xFF,0x75,0x5B};
    std::array<unsigned char,sizeof(expected)> b{};
    if(!read(imageBase+lookupRead,b) || std::memcmp(b.data(),expected,sizeof(expected))) return false;
    U base{};
    auto* fn=RtlLookupFunctionEntry(imageBase+lookupRead,&base,nullptr);
    if(!fn || base!=imageBase || (fn->UnwindData&1)) return false;
    U begin=base+fn->BeginAddress,end=base+fn->EndAddress;
    if(begin>=imageBase+lookupRead || end<=imageBase+lookupRead || imageBase+lookupRead-begin>0x400) return false;
    std::array<unsigned char,8> call{};
    U site=imageBase+playerReturn-5;
    if(!read(site,call) || call[0]!=0xE8 || call[5]!=0x48 || call[6]!=0x85 || call[7]!=0xC0) return false;
    std::int32_t rel{};std::memcpy(&rel,call.data()+1,4);
    if(site+5+rel!=begin) return false;
    std::array<unsigned char,8> prologue{};
    if(!read(begin,prologue) || prologue[0]==0xE9 || prologue[0]==0xEB ||
       (prologue[0]==0xFF && prologue[1]==0x25) ||
       (prologue[0]==0x48 && prologue[1]==0xB8)) return false;
    entry=begin;return true;
}
DWORD WINAPI worker(void*) {
    U lastReport{};
    for(;;) {
        Sleep(pollMs);
        if(!active.load()) continue;
        U ep=epoch.load();
        if(pollEnabled) {
            std::array<Record,capacity> local{};
            if(TryAcquireSRWLockShared(&lock)) {
                local=records;ReleaseSRWLockShared(&lock);
                for(const auto& r:local) if(r.used && r.epoch==ep && r.last.actor) {
                    auto s=observe(r.last.actor,r.last.id,r.last.slot);
                    submit(s,"poll",unknown,0,ep,false);
                }
            }
        }
        U now=GetTickCount64();
        if(now-lastReport>=5000 && TryAcquireSRWLockExclusive(&lock)) {
            std::fprintf(output,"HEARTBEAT tick=%llu epoch=%llu target_calls=%llu dropped=%llu events=%llu capped=%u\n",
                now,epoch.load(),calls.load(),dropped.load(),written,unsigned(written>=maxEvents));
            std::fflush(output);lastReport=now;ReleaseSRWLockExclusive(&lock);
        }
    }
}
void install() {
    if(installed.load()) return;
    printSite("combat_creation",imageBase+combatCall);
    printSite("lookup_read",imageBase+lookupRead);
    printSite("player_call",imageBase+playerReturn-5);
    if(!resolveEntry()) {std::fputs("DISABLED validation failed; no game code changed\n",output);std::fflush(output);return;}
    printSite("lookup_entry_before",entry);
    MH_STATUS s=MH_Initialize();
    if(s!=MH_OK && s!=MH_ERROR_ALREADY_INITIALIZED) {
        std::fprintf(output,"DISABLED MH_Initialize=%d\n",int(s));std::fflush(output);return;
    }
    s=MH_CreateHook(reinterpret_cast<void*>(entry),reinterpret_cast<void*>(&hook),reinterpret_cast<void**>(&original));
    if(s!=MH_OK) {std::fprintf(output,"DISABLED MH_CreateHook=%d\n",int(s));std::fflush(output);return;}
    s=MH_EnableHook(reinterpret_cast<void*>(entry));
    if(s!=MH_OK) {
        MH_RemoveHook(reinterpret_cast<void*>(entry));
        std::fprintf(output,"DISABLED MH_EnableHook=%d\n",int(s));std::fflush(output);return;
    }
    installed.store(true);
    std::fprintf(output,"INSTALLED GetFireNode entry=%llX read=%llX mode=reader-only hardware_breakpoints=0\n",entry-imageBase,lookupRead);
    std::fflush(output);
    HANDLE h=CreateThread(nullptr,0,worker,nullptr,0,nullptr);
    if(h) CloseHandle(h);
    else {std::fputs("POLL_UNAVAILABLE hook observations still enabled\n",output);std::fflush(output);}
}
void reset(bool enabled,D reason) {
    active.store(false);
    AcquireSRWLockExclusive(&lock);
    records={};++epoch;
    std::fprintf(output,"SESSION_STATE epoch=%llu message=%lu active=%u\n",epoch.load(),static_cast<unsigned long>(reason),unsigned(enabled&&installed.load()));
    std::fflush(output);
    active.store(enabled&&installed.load());
    ReleaseSRWLockExclusive(&lock);
}
void onMessage(Message* m) {
    if(!m) return;
    if(m->type==1) install();
    else if(m->type==2) reset(false,m->type);
    else if(m->type==3) reset(m->data!=nullptr,m->type);
    else if(m->type==8) reset(true,m->type);
}
constexpr const char* ini=".\\Data\\F4SE\\Plugins\\WeaponNodeTrace.ini";
D config(const char* name,D fallback) {
    char def[32]{},value[64]{};
    std::snprintf(def,sizeof(def),"0x%lX",static_cast<unsigned long>(fallback));
    GetPrivateProfileStringA("Trace",name,def,value,sizeof(value),ini);
    char* end{};unsigned long r=std::strtoul(value,&end,0);
    return end!=value && !*end?static_cast<D>(r):fallback;
}
void loadTargets() {
    char value[512]{};
    GetPrivateProfileStringA("Trace","ActorFormIDs","",value,sizeof(value),ini);
    if(!value[0]) {
        D legacy=config("ActorFormID",0);
        if(legacy) {actorIDs[0]=legacy;actorCount=1;}
        return;
    }
    std::array<D,16> ids{};unsigned count=0;
    char* ctx{};for(char* p=strtok_s(value,",; ",&ctx);p && count<ids.size();p=strtok_s(nullptr,",; ",&ctx)) {
        char* end{};D id=static_cast<D>(std::strtoul(p,&end,0));
        if(id && end!=p && !*end && std::find(ids.begin(),ids.begin()+count,id)==ids.begin()+count) ids[count++]=id;
    }
    if(count) {actorIDs=ids;actorCount=count;}
}
}

extern "C" {
__declspec(dllexport) extern const VersionData F4SEPlugin_Version={1,3,"WeaponNodeTrace","",0,0,{runtime},0,0,0,{}};
__declspec(dllexport) bool F4SEPlugin_Load(const Interface* f4se) {
    if(!f4se || f4se->isEditor || f4se->runtimeVersion!=runtime || !f4se->query || !f4se->handle) return false;
    imageBase=reinterpret_cast<U>(GetModuleHandleW(nullptr));
    loadTargets();
    weaponFilter=config("WeaponFormID",0);
    pollMs=std::clamp(config("PollMs",pollMs),100u,2000u);
    maxEvents=std::clamp(config("MaxEvents",maxEvents),1000u,200000u);
    pollEnabled=config("EnablePolling",1)!=0;
    if(!imageBase || fopen_s(&output,"Data\\F4SE\\Plugins\\WeaponNodeTrace.log","a") || !output) return false;
    SYSTEMTIME t{};GetLocalTime(&t);
    std::fprintf(output,"\nSESSION v3 %04u-%02u-%02u %02u:%02u:%02u runtime=%08lX base=%016llX poll=%u weaponFilter=%08lX\n",
        unsigned(t.wYear),unsigned(t.wMonth),unsigned(t.wDay),unsigned(t.wHour),unsigned(t.wMinute),unsigned(t.wSecond),
        static_cast<unsigned long>(runtime),imageBase,pollMs,static_cast<unsigned long>(weaponFilter));
    std::fputs("OBSERVATION ONLY: reader stacks are not writer stacks; samples can race and miss transitions. No debug registers or exception handler. Hook installation uses MinHook once.\nTARGETS",output);
    for(unsigned i=0;i<actorCount;++i) std::fprintf(output," %08lX",static_cast<unsigned long>(actorIDs[i]));
    std::fputc('\n',output);std::fflush(output);
    auto* m=static_cast<Messaging*>(f4se->query(1));
    if(!m || !m->version || !m->listen || !m->listen(f4se->handle(),"F4SE",onMessage)) {
        std::fputs("DISABLED messaging registration failed\n",output);std::fclose(output);output=nullptr;return false;
    }
    return true;
}
}
#ifdef TRACE_SELFTEST
int main() {
    alignas(8) std::array<unsigned char,32> bytes{};
    U v=0x6FFF0000010A;D refs=7;
    std::memcpy(bytes.data(),&v,8);std::memcpy(bytes.data()+8,&refs,4);
    auto n=nodeAt(reinterpret_cast<U>(bytes.data()));
    if(!n.readable || n.vt!=v || n.refs!=7 || std::strcmp(classification(n),"vtable-not-in-image")) return 1;
    Snapshot a{},b{};a.status=b.status=Status::found;a.node=b.node=n;
    if(!(a==b)) return 2;
    b.node.refs=0;
    if(std::strcmp(transition(a,b),"REFCOUNT_SAMPLE_CHANGE")) return 3;
    b.node.address+=8;
    if(std::strcmp(transition(a,b),"CACHE_POINTER_CHANGE")) return 4;
    b=a;b.node.vt=1;
    if(std::strcmp(transition(a,b),"NODE_HEADER_CHANGE")) return 5;
    if(nodeAt(1).readable || !selected(0x0600CCA0) || selected(0x14)) return 6;
    a.id=0x0600CCA0;a.slot=0;
    auto* r=findRecord(a,1,true);if(!r) return 7;
    r->last=a;
    if(findRecord(a,1,false)!=r || findRecord(a,2,false)) return 8;
    return 0;
}
#endif
