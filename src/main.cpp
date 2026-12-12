#include <windows.h>
#include <intrin.h>
#include <MinHook.h>
#include <safetyhook.hpp>
#include <array>
#include <atomic>
#include <algorithm>
#include <initializer_list>
#include <utility>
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
bool pollEnabled=true, traceAllocator=true, traceWrites=true;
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
enum class WatchedKind : unsigned { node, data, parent };
struct Watched {
    U address{},data{},node{},actor{},ep{},lastSeen{},generation{};
    D id{},slot{};
    WatchedKind kind{};
};
constexpr unsigned historySize=192;
std::array<Watched,historySize> history{};
constexpr unsigned filterSize=512;
std::array<std::atomic<U>,filterSize> watchedFilter{};
U sequence{},generation{},lifeEvents{},historyEvictions{};
std::atomic<U> lifeDrops{};
unsigned hashIndex(U a) {
    a=(a>>3)^(a>>29);a*=0x9E3779B97F4A7C15ULL;
    return unsigned(a>>(64-9));
}
bool mightWatch(U a) {
    if(!a) return false;
    unsigned idx=hashIndex(a);
    for(unsigned i=0;i<filterSize;++i) {
        U v=watchedFilter[(idx+i)&(filterSize-1)].load(std::memory_order_acquire);
        if(v==a) return true;
        if(!v) return false;
    }
    return false;
}
bool insertWatch(U a) {
    unsigned idx=hashIndex(a);
    for(unsigned i=0;i<filterSize;++i) {
        auto& cell=watchedFilter[(idx+i)&(filterSize-1)];
        U v=cell.load(std::memory_order_relaxed);
        if(v==a) return true;
        if(!v) {cell.store(a,std::memory_order_release);return true;}
    }
    return false;
}
void rebuildWatchFilter() {
    for(auto& cell:watchedFilter) cell.store(0,std::memory_order_release);
    for(auto& w:history) if(w.address) insertWatch(w.address);
}
void trackOne(const Snapshot& s,U address,WatchedKind kind,U ep) {
    if(!ptr(address)) return;
    Watched* best=&history[0];
    for(auto& w:history) {
        if(w.address==address && w.ep==ep && w.id==s.id && w.slot==s.slot && w.kind==kind && w.data==s.data && w.node==s.node.address) {
            w.lastSeen=++sequence;return;
        }
        if(w.lastSeen<best->lastSeen) best=&w;
    }
    if(best->address) ++historyEvictions;
    *best={address,s.data,s.node.address,s.actor,ep,++sequence,++generation,s.id,s.slot,kind};
    if(!insertWatch(address) || (historyEvictions && historyEvictions%64==0)) rebuildWatchFilter();
}
void remember(const Snapshot& s,U ep) {
    if(s.status!=Status::found) return;
    trackOne(s,s.data,WatchedKind::data,ep);
    trackOne(s,s.node.address,WatchedKind::node,ep);
    if(s.node.readable && imageAddress(s.node.vt)) {
        U p=s.node.address;
        for(unsigned i=0;i<6;++i) {
            U parent=get<U>(p+0x28);
            if(!ptr(parent) || parent==p || parent==s.node.address || !imageAddress(get<U>(parent))) break;
            trackOne(s,parent,WatchedKind::parent,ep);p=parent;
        }
    }
}
const char* kindText(WatchedKind k) {
    switch(k) {case WatchedKind::node:return "node";case WatchedKind::data:return "data";default:return "ancestor";}
}
void stackLines(U caller,const CONTEXT* seed) {
    char where[320]{};
    location(caller,where,sizeof(where));std::fprintf(output,"  caller=%s\n",where);
    if(!seed) {
        void* frames[24]{};
        auto n=CaptureStackBackTrace(2,24,frames,nullptr);
        for(USHORT i=0;i<n;++i) {
            location(reinterpret_cast<U>(frames[i]),where,sizeof(where));
            std::fprintf(output,"  stack[%u]=%s\n",unsigned(i),where);
        }
        return;
    }
    CONTEXT c=*seed;
    for(unsigned i=0;i<20 && ptr(c.Rip,1) && ptr(c.Rsp);++i) {
        location(c.Rip,where,sizeof(where));std::fprintf(output,"  engine_stack[%u]=%s\n",i,where);
        DWORD64 base{};auto* f=RtlLookupFunctionEntry(c.Rip,&base,nullptr);U old=c.Rsp;
        if(f) {
            PVOID h{};DWORD64 frame{};
            __try { RtlVirtualUnwind(UNW_FLAG_NHANDLER,base,c.Rip,f,&c,&h,&frame,nullptr); }
            __except(EXCEPTION_EXECUTE_HANDLER) {break;}
        } else { c.Rip=get<U>(c.Rsp);c.Rsp+=8; }
        if(c.Rsp<=old || c.Rsp-old>0x100000) break;
    }
}
void lifecycle(const char* event,U object,U caller,U operation,U value=unknown,U aux=unknown,const CONTEXT* seed=nullptr) {
    if(!active.load(std::memory_order_relaxed) || !mightWatch(object)) return;
    if(!TryAcquireSRWLockExclusive(&lock)) {++lifeDrops;return;}
    U ep=epoch.load();bool emitted=false;
    if(active.load() && output && written<maxEvents) {
        for(auto& w:history) {
            if(w.ep!=ep || w.address!=object || written>=maxEvents) continue;
            U cache=unknown;const bool cacheOk=ptr(w.data) && read(w.data+0x30,cache);
            const bool dataType=cacheOk && get<U>(w.data)==imageBase+0x256AEE0;
            char where[320]{};location(operation,where,sizeof(where));
            std::fprintf(output,"tick=%llu epoch=%llu tid=%lu event=%s attribution=direct-operation actor=%08lX slot=%lu watched=%s object=%016llX data=%016llX node=%016llX association=%llu operation=%s value=%016llX aux=%016llX cacheNow=%016llX cacheTypeValid=%u cacheMatches=%u\n",
                GetTickCount64(),ep,static_cast<unsigned long>(GetCurrentThreadId()),event,
                static_cast<unsigned long>(w.id),static_cast<unsigned long>(w.slot),kindText(w.kind),
                object,w.data,w.node,w.generation,where,value,aux,cache,unsigned(dataType),unsigned(dataType&&w.node&&cache==w.node));
            if(std::strcmp(event,"ALLOCATION_REUSE")==0) w.generation=++generation;
            ++written;++lifeEvents;emitted=true;
        }
        if(emitted) {stackLines(caller,seed);std::fflush(output);}
    }
    ReleaseSRWLockExclusive(&lock);
}
using DeleteThis=void(*)(void*);
using ScalarDtor=void*(*)(void*,D);
using OneArg=void(*)(void*);
using Reset3D=void(*)(void*,bool,D,bool,D);
using HeapFree=void(*)(void*,void*,bool);
using HeapAlloc=void*(*)(void*,size_t,D,bool);
DeleteThis oldDelete{};
ScalarDtor oldNodeDtor{},oldDataDtor{};
OneArg oldDataBody{},oldParentClear{},oldSizedFree{};
Reset3D oldReset3D{};
HeapFree oldHeapFree{};
HeapAlloc oldHeapAlloc{};
U heapFreeTarget{},heapAllocTarget{};
void deleteHook(void* p) {
    U a=reinterpret_cast<U>(p);
    if(active.load(std::memory_order_relaxed) && mightWatch(a))
        lifecycle("DELETE_THIS",a,reinterpret_cast<U>(_ReturnAddress()),imageBase+0x16BABF0,get<D>(a+8,D(-1)));
    oldDelete(p);
}
void* nodeDtorHook(void* p,D flags) {
    U a=reinterpret_cast<U>(p),caller=reinterpret_cast<U>(_ReturnAddress());
    bool watch=active.load(std::memory_order_relaxed)&&mightWatch(a);
    if(watch) lifecycle("NODE_DTOR_ENTER",a,caller,imageBase+0x16BFE50,flags);
    auto* ret=oldNodeDtor(p,flags);
    if(watch) lifecycle("NODE_DTOR_RETURN",a,caller,imageBase+0x16BFE50,flags);
    return ret;
}
void* dataDtorHook(void* p,D flags) {
    U a=reinterpret_cast<U>(p),caller=reinterpret_cast<U>(_ReturnAddress());
    bool watch=active.load(std::memory_order_relaxed)&&mightWatch(a);
    if(watch) lifecycle("EQUIPPED_DATA_DTOR_ENTER",a,caller,imageBase+0xD4A460,flags);
    auto* ret=oldDataDtor(p,flags);
    if(watch) lifecycle("EQUIPPED_DATA_DTOR_RETURN",a,caller,imageBase+0xD4A460,flags);
    return ret;
}
void dataBodyHook(void* p) {
    U a=reinterpret_cast<U>(p);
    if(active.load(std::memory_order_relaxed)&&mightWatch(a))
        lifecycle("EQUIPPED_DATA_DESTROY_BODY",a,reinterpret_cast<U>(_ReturnAddress()),imageBase+0xD30040,get<U>(a+0x30,unknown));
    oldDataBody(p);
}
void parentClearHook(void* p) {
    U a=reinterpret_cast<U>(p);
    if(active.load(std::memory_order_relaxed)&&mightWatch(a))
        lifecycle("PARENT_CLEAR_PATH",a,reinterpret_cast<U>(_ReturnAddress()),imageBase+0x16C91E0,get<U>(a+0x28,unknown),0);
    oldParentClear(p);
}
void sizedFreeHook(void* p) {
    U a=reinterpret_cast<U>(p);
    if(active.load(std::memory_order_relaxed)&&mightWatch(a))
        lifecycle("ENGINE_DELETE_REQUEST",a,reinterpret_cast<U>(_ReturnAddress()),imageBase+0x1E03A0);
    oldSizedFree(p);
}
U unifiedHeap(const char*,U,U,U,U=0);
U nativeFreeBegin(U,U);
void nativeFreeEnd(U,U,U);
void nativeAllocReuse(U,U,U);
void freeHook(void* self,void* p,bool aligned) {
    U a=reinterpret_cast<U>(p),caller=reinterpret_cast<U>(_ReturnAddress());
    bool watch=active.load(std::memory_order_relaxed)&&mightWatch(a);
    if(watch) lifecycle("DEALLOCATE_ENTER",a,caller,heapFreeTarget,aligned);
    U unifiedToken=unifiedHeap("U_FREE_ENTER",a,caller,unknown);
    U nativeToken=nativeFreeBegin(a,caller);
    oldHeapFree(self,p,aligned);
    if(nativeToken) nativeFreeEnd(a,caller,nativeToken);
    if(unifiedToken) unifiedHeap("U_FREE_RETURN",a,caller,unknown,unifiedToken);
    if(watch) lifecycle("DEALLOCATE_RETURN",a,caller,heapFreeTarget,aligned);
}
void* allocHook(void* self,size_t size,D alignment,bool required) {
    U caller=reinterpret_cast<U>(_ReturnAddress());
    void* p=oldHeapAlloc(self,size,alignment,required);
    U a=reinterpret_cast<U>(p);
    nativeAllocReuse(a,caller,size);
    unifiedHeap("U_ALLOC_ADDRESS_MATCH",a,caller,size);
    if(active.load(std::memory_order_relaxed)&&mightWatch(a))
        lifecycle("ALLOCATION_REUSE",a,caller,heapAllocTarget,size,alignment);
    return p;
}
void reset3DHook(void* self,bool reload,D add,bool queue,D exclude) {
    U a=reinterpret_cast<U>(self);
    D id=active.load(std::memory_order_relaxed)?get<D>(a+0x14):0;
    if(selected(id) && actorMatches(a,id)) {
        U caller=reinterpret_cast<U>(_ReturnAddress());
        if(TryAcquireSRWLockExclusive(&lock)) {
            if(output && active.load() && written<maxEvents) {
                std::fprintf(output,"tick=%llu epoch=%llu tid=%lu event=ACTOR_RESET3D_REQUEST actor=%08lX actorPtr=%016llX reload=%u flags=%08lX queue=%u exclude=%08lX\n",GetTickCount64(),epoch.load(),static_cast<unsigned long>(GetCurrentThreadId()),static_cast<unsigned long>(id),a,unsigned(reload),static_cast<unsigned long>(add),unsigned(queue),static_cast<unsigned long>(exclude));
                stackLines(caller,nullptr);++written;++lifeEvents;std::fflush(output);
            }
            ReleaseSRWLockExclusive(&lock);
        } else ++lifeDrops;
    }
    oldReset3D(self,reload,add,queue,exclude);
}
CONTEXT engineContext(const SafetyHookContext& c,U site) {
    CONTEXT x{};x.ContextFlags=CONTEXT_CONTROL|CONTEXT_INTEGER;
    x.Rip=site;x.Rsp=c.rsp;x.Rbp=c.rbp;x.Rax=c.rax;x.Rbx=c.rbx;x.Rcx=c.rcx;x.Rdx=c.rdx;
    x.Rsi=c.rsi;x.Rdi=c.rdi;x.R8=c.r8;x.R9=c.r9;x.R10=c.r10;x.R11=c.r11;x.R12=c.r12;x.R13=c.r13;x.R14=c.r14;x.R15=c.r15;
    x.EFlags=static_cast<D>(c.rflags);return x;
}
void cacheWritePath(SafetyHookContext& c,U site,U offset,bool lookup) {
    if(!active.load(std::memory_order_relaxed)) return;
    U data=get<U>(c.rsp+offset);
    if(!ptr(data) || get<U>(data)!=imageBase+0x256AEE0) return;
    if(lookup) {
        U a=c.rsi;D id=get<D>(a+0x14);
        if(selected(id) && actorMatches(a,id) && TryAcquireSRWLockExclusive(&lock)) {
            if(active.load()) {
                Snapshot snap{};snap.status=Status::found;snap.id=id;snap.actor=a;
                snap.slot=get<D>(c.rsp+0x38,D(-1));snap.data=data;snap.cache=data+0x30;
                snap.weapon=get<D>(get<U>(c.rsp+0x20)+0x14);
                snap.node=nodeAt(get<U>(data+0x30));
                trackOne(snap,data,WatchedKind::data,epoch.load());
                if(ptr(c.rdi)) {
                    snap.node=nodeAt(c.rdi);remember(snap,epoch.load());
                }
            }
            ReleaseSRWLockExclusive(&lock);
        }
    }
    if(!mightWatch(data)) return;
    CONTEXT x=engineContext(c,imageBase+site);
    lifecycle(lookup?"CACHE_ASSIGN_PATH":"CACHE_CLEAR_PATH",data,0,imageBase+site+5,c.rdi,get<U>(data+0x30,unknown),&x);
}
void midAssign(SafetyHookContext& c) { cacheWritePath(c,0xC82C13,0x40,true); }
void midClear(SafetyHookContext& c) { cacheWritePath(c,0xC60FE7,0x48,false); }
SafetyHookMid* assignHook{},*clearHook{};
bool traceOwnership=true;
void ownershipReject(SafetyHookContext&);
bool traceNativeLifetime=true;
void nativeCombat(SafetyHookContext&);
#include "unified.hpp"
#include "ownership.hpp"
#include "native_lifetime.hpp"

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
    if(s.status==Status::found && (first || !(r->last==s))) {
        remember(s,ep);
        if(first || r->last.data!=s.data || r->last.node.address!=s.node.address || r->last.node.vt!=s.node.vt)
            unifiedWeaponLocked(s,caller);
    }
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
            nativeFlush();
            ownershipFlush();
            unifiedFlush();
            std::fprintf(output,"HEARTBEAT tick=%llu epoch=%llu target_calls=%llu dropped=%llu lifecycle_drops=%llu lifecycle_events=%llu history_evictions=%llu events=%llu capped=%u\n",
                now,epoch.load(),calls.load(),dropped.load(),lifeDrops.load(),lifeEvents,historyEvictions,written,unsigned(written>=maxEvents));
            std::fflush(output);lastReport=now;ReleaseSRWLockExclusive(&lock);
        }
    }
}
bool equalBytes(U address,std::initializer_list<unsigned char> expected) {
    if(expected.size()>32) return false;
    std::array<unsigned char,32> buf{};
    SIZE_T got{};
    return ReadProcessMemory(GetCurrentProcess(),reinterpret_cast<LPCVOID>(address),buf.data(),expected.size(),&got) &&
        got==expected.size() && std::equal(expected.begin(),expected.end(),buf.begin());
}
bool executable(U address) {
    MEMORY_BASIC_INFORMATION m{};
    if(!ptr(address,1) || !VirtualQuery(reinterpret_cast<LPCVOID>(address),&m,sizeof(m)) || m.State!=MEM_COMMIT || (m.Protect&PAGE_GUARD)) return false;
    auto p=m.Protect&0xff;
    return p==PAGE_EXECUTE || p==PAGE_EXECUTE_READ || p==PAGE_EXECUTE_READWRITE || p==PAGE_EXECUTE_WRITECOPY;
}
template<class F> bool attach(const char* name,U address,F detour,F& orig) {
    char where[320]{};location(address,where,sizeof(where));
    if(!executable(address)) {std::fprintf(output,"HOOK_SKIP %s address=%s reason=not-executable\n",name,where);return false;}
    auto result=MH_CreateHook(reinterpret_cast<void*>(address),reinterpret_cast<void*>(detour),reinterpret_cast<void**>(&orig));
    if(result==MH_OK) {
        result=MH_EnableHook(reinterpret_cast<void*>(address));
        if(result!=MH_OK) MH_RemoveHook(reinterpret_cast<void*>(address));
    }
    std::fprintf(output,"HOOK %s address=%s result=%d\n",name,where,int(result));std::fflush(output);
    return result==MH_OK;
}
template<class F> void checked(const char* name,U rva,std::initializer_list<unsigned char> bytes,F hookFn,F& orig) {
    U a=imageBase+rva;
    if(!equalBytes(a,bytes)) {printSite(name,a);std::fprintf(output,"HOOK_SKIP %s reason=unexpected-bytes\n",name);return;}
    attach(name,a,hookFn,orig);
}
U jumpTarget(U a) {
    std::array<unsigned char,16> b{};if(!read(a,b)) return 0;
    std::int32_t rel{};
    if(b[0]==0xE9) {std::memcpy(&rel,b.data()+1,4);return a+5+rel;}
    if(b[0]==0xFF && b[1]==0x25) {std::memcpy(&rel,b.data()+2,4);return get<U>(a+6+rel);}
    if(b[0]==0x48 && b[1]==0xB8 && b[10]==0xFF && b[11]==0xE0) {U t{};std::memcpy(&t,b.data()+2,8);return t;}
    return 0;
}
U allocatorTarget(const char* name,U rva,std::initializer_list<unsigned char> signature) {
    U a=imageBase+rva;printSite(name,a);
    if(equalBytes(a,signature)) return a;
    U target=a;
    HMODULE addictol=GetModuleHandleW(L"Addictol.dll");
    for(unsigned i=0;i<4;++i) {
        U next=jumpTarget(target);
        if(!next || next==target || !executable(next)) break;
        target=next;
        MEMORY_BASIC_INFORMATION m{};
        if(addictol && VirtualQuery(reinterpret_cast<LPCVOID>(target),&m,sizeof(m)) && m.Type==MEM_IMAGE &&
            m.AllocationBase==addictol && !jumpTarget(target)) {
            char where[320]{};location(target,where,sizeof(where));
            std::fprintf(output,"ALLOCATOR_REDIRECT %s target=%s source=engine-tail-jump\n",name,where);return target;
        }
    }
    std::fprintf(output,"HOOK_SKIP %s reason=unknown-detour\n",name);return 0;
}
void installMid(const char* name,U rva,std::initializer_list<unsigned char> bytes,SafetyHookMid*& storage,safetyhook::MidHookFn fn) {
    U a=imageBase+rva;
    if(!equalBytes(a,bytes)) {printSite(name,a);std::fprintf(output,"HOOK_SKIP %s reason=unexpected-bytes\n",name);return;}
    auto h=SafetyHookMid::create(reinterpret_cast<void*>(a),fn,SafetyHookMid::StartDisabled);
    if(!h) {std::fprintf(output,"HOOK_SKIP %s reason=mid-create-failed\n",name);return;}
    if(h->original_bytes().size()!=5) {std::fprintf(output,"HOOK_SKIP %s reason=unsafe-overwrite-length actual=%zu\n",name,h->original_bytes().size());return;}
    storage=new SafetyHookMid(std::move(*h));
    if(!storage->enable()) {delete storage;storage=nullptr;std::fprintf(output,"HOOK_SKIP %s reason=mid-enable-failed\n",name);return;}
    std::fprintf(output,"HOOK %s rva=%llX writer=%llX result=0\n",name,rva,rva+5);std::fflush(output);
}
void installLifecycle() {
    checked("NiRefObject_DeleteThis",0x16BABF0,{0x48,0x85,0xC9,0x74,0x0B,0x48,0x8B,0x01,0xBA,1,0,0,0,0x48,0xFF,0x20,0xC3},&deleteHook,oldDelete);
    if(get<U>(imageBase+0x26849B8)==imageBase+0x16BFE50)
        checked("NiNode_scalar_dtor",0x16BFE50,{0x48,0x89,0x5C,0x24,8,0x48,0x89,0x6C,0x24,0x18,0x48,0x89,0x74,0x24,0x20,0x57},&nodeDtorHook,oldNodeDtor);
    else std::fputs("HOOK_SKIP NiNode_scalar_dtor reason=vtable-mismatch\n",output);
    if(get<U>(imageBase+0x256AEE0)==imageBase+0xD4A460)
        checked("EquippedWeaponData_scalar_dtor",0xD4A460,{0x48,0x89,0x5C,0x24,8,0x57,0x48,0x83,0xEC,0x20,0x8B,0xDA,0x48,0x8B,0xF9,0xE8,0xCC,0x5B,0xFE,0xFF},&dataDtorHook,oldDataDtor);
    else std::fputs("HOOK_SKIP EquippedWeaponData_scalar_dtor reason=vtable-mismatch\n",output);
    checked("EquippedWeaponData_destructor_body",0xD30040,{0x40,0x53,0x57,0x48,0x83,0xEC,0x28,0x48,0x8B,0x79,0x20,0x48,0x8D,0x05,0x8E,0xAE,0x83},&dataBodyHook,oldDataBody);
    checked("NiAVObject_clear_parent",0x16C91E0,{0x48,0xC7,0x41,0x28,0,0,0,0,0xC3},&parentClearHook,oldParentClear);
    checked("Actor_Reset3D",0xC742F0,{0x48,0x89,0x5C,0x24,8,0x48,0x89,0x6C,0x24,0x10,0x48,0x89,0x74,0x24,0x18,0x57},&reset3DHook,oldReset3D);
    checked("engine_delete_wrapper",0x1E03A0,{0x40,0x53,0x48,0x83,0xEC,0x30,0x48,0xC7,0x44,0x24,0x20,0xFE,0xFF,0xFF,0xFF,0x48,0x8B,0xD9},&sizedFreeHook,oldSizedFree);
    if(traceAllocator) {
        heapFreeTarget=allocatorTarget("MemoryManager_Deallocate",0x1658240,{0x48,0x85,0xD2,0x0F,0x84,0x0A,1,0,0,0x48,0x89,0x5C,0x24,8,0x48,0x89});
        heapAllocTarget=allocatorTarget("MemoryManager_Allocate",0x1657DE0,{0x48,0x89,0x5C,0x24,0x10,0x48,0x89,0x6C,0x24,0x18,0x48,0x89,0x74,0x24,0x20,0x57});
        if(heapFreeTarget) attach("deallocate",heapFreeTarget,&freeHook,oldHeapFree);
        if(heapAllocTarget && heapAllocTarget!=heapFreeTarget) attach("allocate",heapAllocTarget,&allocHook,oldHeapAlloc);
    }
    if(traceWrites) {
        installMid("fire_node_cache_assign",0xC82C13,{0x48,0x8B,0x44,0x24,0x40,0x48,0x89,0x78,0x30},assignHook,&midAssign);
        installMid("fire_node_cache_clear",0xC60FE7,{0x48,0x8B,0x44,0x24,0x48,0x48,0x89,0x78,0x30},clearHook,&midClear);
    }
    std::fflush(output);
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
    installLifecycle();
    installUnified();
    installOwnership();
    installNativeLifetime();
    installed.store(true);
    std::fprintf(output,"INSTALLED GetFireNode entry=%llX read=%llX mode=lifecycle hardware_breakpoints=0\n",entry-imageBase,lookupRead);
    std::fflush(output);
    HANDLE h=CreateThread(nullptr,0,worker,nullptr,0,nullptr);
    if(h) CloseHandle(h);
    else {std::fputs("POLL_UNAVAILABLE hook observations still enabled\n",output);std::fflush(output);}
}
void reset(bool enabled,D reason) {
    active.store(false);
    AcquireSRWLockExclusive(&lock);
    nativeFlush();
    ownershipFlush();
    unifiedFlush();unifiedReset();
    records={};history={};rebuildWatchFilter();++epoch;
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
__declspec(dllexport) extern const VersionData F4SEPlugin_Version={1,9,"WeaponNodeTrace","",0,0,{runtime},0,0,0,{}};
__declspec(dllexport) bool F4SEPlugin_Load(const Interface* f4se) {
    if(!f4se || f4se->isEditor || f4se->runtimeVersion!=runtime || !f4se->query || !f4se->handle) return false;
    imageBase=reinterpret_cast<U>(GetModuleHandleW(nullptr));
    loadTargets();
    weaponFilter=config("WeaponFormID",0);
    pollMs=std::clamp(config("PollMs",pollMs),100u,2000u);
    maxEvents=std::clamp(config("MaxEvents",maxEvents),1000u,200000u);
    pollEnabled=config("EnablePolling",1)!=0;
    traceAllocator=config("TraceAllocator",1)!=0;
    traceWrites=config("TraceCacheWrites",1)!=0;
    traceFormIDs=config("TraceFormIDs",1)!=0;
    traceOwnership=config("TraceFormOwnership",1)!=0;
    traceNativeLifetime=config("TraceNativeLifetime",1)!=0;
    traceEffects=config("TraceEffects",1)!=0;
    traceCombatStrings=config("TraceCombatStrings",1)!=0;
    traceStringRelease=config("TraceStringRelease",0)!=0;
    traceFormRequests=config("TraceFormRequests",0)!=0;
    traceProjectiles=config("TraceProjectiles",1)!=0;
    traceGenerations=config("TraceGenerations",1)!=0;
    effectSampleDivisor=std::clamp(config("EffectSampleDivisor",64),1u,1024u);
    if(effectSampleDivisor&(effectSampleDivisor-1)) effectSampleDivisor=64;
    if(!imageBase || fopen_s(&output,"Data\\F4SE\\Plugins\\WeaponNodeTrace.log","a") || !output) return false;
    SYSTEMTIME t{};GetLocalTime(&t);
    std::fprintf(output,"\nSESSION v9 %04u-%02u-%02u %02u:%02u:%02u runtime=%08lX base=%016llX poll=%u weaponFilter=%08lX\n",
        unsigned(t.wYear),unsigned(t.wMonth),unsigned(t.wDay),unsigned(t.wHour),unsigned(t.wMinute),unsigned(t.wSecond),
        static_cast<unsigned long>(runtime),imageBase,pollMs,static_cast<unsigned long>(weaponFilter));
    std::fprintf(output,"CLOCK_ANCHOR tick=%llu local_time=%02u:%02u:%02u.%03u\n",GetTickCount64(),unsigned(t.wHour),unsigned(t.wMinute),unsigned(t.wSecond),unsigned(t.wMilliseconds));
    std::fputs("LIFECYCLE: samples are not writer attribution; CACHE_*_PATH captures impending native stores, DELETE/DEALLOCATE events capture operation callers; historical addresses may be reused. No debug registers or exception handler.\nTARGETS",output);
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
namespace {
U testMidValue{},testMidRdx{};
void testMidCallback(SafetyHookContext& ctx) {
    testMidValue=get<U>(ctx.rsp+8,unknown);
    testMidRdx=ctx.rdx;
}
bool testMidHook() {
    constexpr unsigned char code[]{0x48,0x89,0x4C,0x24,0x08,0x48,0x8B,0x44,0x24,0x08,0x48,0x03,0xC2,0xC3};
    void* p=VirtualAlloc(nullptr,4096,MEM_RESERVE|MEM_COMMIT,PAGE_EXECUTE_READWRITE);
    if(!p) return false;
    std::memcpy(p,code,sizeof(code));FlushInstructionCache(GetCurrentProcess(),p,sizeof(code));
    using TestFn=U(*)(U,U);auto f=reinterpret_cast<TestFn>(p);
    bool pass=f(3,4)==7;
    {
        auto h=SafetyHookMid::create(reinterpret_cast<U>(p)+5,&testMidCallback,SafetyHookMid::StartDisabled);
        if(!h || h->original_bytes().size()!=5 || !h->enable()) pass=false;
        else if(f(0x1234,0x55)!=0x1289 || testMidValue!=0x1234 || testMidRdx!=0x55) pass=false;
    }
    pass=pass && f(9,11)==20;VirtualFree(p,0,MEM_RELEASE);return pass;
}
}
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
    a.data=reinterpret_cast<U>(bytes.data());a.node.address=a.data+8;
    trackOne(a,a.data,WatchedKind::data,1);
    trackOne(a,a.node.address,WatchedKind::node,1);
    if(!mightWatch(a.data)||!mightWatch(a.node.address)) return 9;
    unsigned entries=0;for(auto& w:history) if(w.address) ++entries;
    trackOne(a,a.data,WatchedKind::data,1);
    unsigned after=0;for(auto& w:history) if(w.address) ++after;
    if(entries!=2||after!=2 || mightWatch(a.data+0x1000)) return 10;
    if(!testMidHook()) return 11;
    if(!testUnified()) return 12;
    if(!testOwnership()) return 13;
    if(!testNativeLifetime()) return 14;
    return 0;
}
#endif
