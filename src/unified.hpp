bool traceFormIDs=true,traceEffects=true,traceCombatStrings=true,traceStringRelease=false,traceFormRequests=false;
bool equalBytes(U,std::initializer_list<unsigned char>);
bool executable(U);
U jumpTarget(U);
void printSite(const char*,U);
constexpr unsigned uSlots=4096,uWatchSlots=8192;
struct URecord {
    const char* event{};
    U object{},caller{},key{},count{},reported{},first{},last{},aux{},header{};
    D id{},tid{},type{};
};
std::array<URecord,uSlots> uRecords{};
std::array<std::atomic<U>,uWatchSlots> uWatch{};
std::atomic<U> uDropped{},uWatchEvicted{},uTotal{};
U uFull{},uStackCount{},uRecordsUsed{};
U cetBase{};
SafetyHookMid* uForm{},*uFormEntry{},*uList{},*uActor{},*uEffectIn{},*uEffectDispatch{},*uEffectDtor{},*uString{},*uRelease{};
thread_local U uActorList{},uActorPtr{},uActorEpoch{};
thread_local D uActorId{};
unsigned uIndex(U x,unsigned mask) {
    x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;
    return unsigned(x)&mask;
}
void uTrack(U a) {
    if(!ptr(a)) return;
    auto& slot=uWatch[uIndex(a,uWatchSlots-1)];
    U previous=slot.exchange(a,std::memory_order_relaxed);
    if(previous && previous!=a) ++uWatchEvicted;
}
bool uWatched(U a) {
    return a && uWatch[uIndex(a,uWatchSlots-1)].load(std::memory_order_relaxed)==a;
}
URecord* uFind(const char* event,U object,U caller,U key,D id,D type) {
    unsigned start=uIndex(object^(caller<<1)^(key<<3)^id^type^reinterpret_cast<U>(event),uSlots-1);
    for(unsigned i=0;i<64;++i) {
        auto& r=uRecords[(start+i)&(uSlots-1)];
        if(!r.event) {
            r.event=event;r.object=object;r.caller=caller;r.key=key;r.id=id;r.type=type;
            ++uRecordsUsed;return &r;
        }
        if(r.event==event && r.object==object && r.caller==caller && r.key==key && r.id==id && r.type==type) return &r;
    }
    return nullptr;
}
void uEmit(URecord& r) {
    if(!output || written>=maxEvents) return;
    char caller[320]{};
    location(r.caller,caller,sizeof(caller));
    std::fprintf(output,"UNIFIED tick=%llu epoch=%llu event=%s id=%08lX object=%016llX caller=%s key=%016llX type=%lu aux=%016llX header=%016llX count=%llu delta=%llu first=%llu last=%llu last_tid=%lu\n",
        GetTickCount64(),epoch.load(),r.event,static_cast<unsigned long>(r.id),r.object,caller,r.key,static_cast<unsigned long>(r.type),r.aux,r.header,r.count,r.count-r.reported,r.first,r.last,static_cast<unsigned long>(r.tid));
    r.reported=r.count;++written;
}
void uRecord(const char* event,U object,U caller,U key,D id,D type,U aux,U header,const CONTEXT* seed=nullptr,bool stack=false) {
    if(!active.load(std::memory_order_relaxed)) return;
    U ep=epoch.load(std::memory_order_relaxed);++uTotal;
    if(!TryAcquireSRWLockExclusive(&lock)) {++uDropped;return;}
    if(active.load() && ep==epoch.load()) {
        auto* r=uFind(event,object,caller,key,id,type);
        if(!r) ++uFull;
        else {
            bool first=!r->count;
            r->last=GetTickCount64();if(first) r->first=r->last;
            ++r->count;r->tid=GetCurrentThreadId();r->aux=aux;r->header=header;
            if(first && written<maxEvents) {
                uEmit(*r);
                if(stack && uStackCount<128) {++uStackCount;stackLines(caller,seed);}
                std::fflush(output);
            }
        }
    }
    ReleaseSRWLockExclusive(&lock);
}
void unifiedFlush() {
    if(!output) return;
    unsigned emitted=0;
    for(auto& r:uRecords) if(r.event && r.count!=r.reported && emitted<256 && written<maxEvents) {uEmit(r);++emitted;}
    std::fprintf(output,"UNIFIED_COVERAGE tick=%llu epoch=%llu total=%llu dropped=%llu table_full=%llu keys=%llu watch_evictions=%llu stack_samples=%llu capped=%u\n",
        GetTickCount64(),epoch.load(),uTotal.load(),uDropped.load(),uFull,uRecordsUsed,uWatchEvicted.load(),uStackCount,unsigned(written>=maxEvents));
}
void unifiedReset() {
    uRecords={};for(auto& a:uWatch) a.store(0,std::memory_order_relaxed);
    uTotal=0;uDropped=0;uWatchEvicted=0;uFull=0;uStackCount=0;uRecordsUsed=0;
}
void unifiedHeap(const char* event,U a,U caller,U size) {
    if(active.load(std::memory_order_relaxed) && uWatched(a))
        uRecord(event,a,caller,0,0,0,size,unknown);
}
void formRequest(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    D id=static_cast<D>(c.rdx);
    if((id&0xff000000)!=0xff000000) return;
    U caller=get<U>(c.rsp),object=0;
    if(caller==imageBase+0x310BC2) object=c.rsi;
    else if(caller==imageBase+0x3127CF) object=c.rbp;
    else if(caller==imageBase+0x31367B) object=c.r14;
    D actual=0;bool matched=object && read(object+0x14,actual) && actual==id;
    D type=matched?get<unsigned char>(object+0x1A):0;
    U vt=matched?get<U>(object,unknown):unknown;
    if(matched) uTrack(object);
    uRecord("FORMID_RELEASE_REQUEST",object,caller,matched?1:0,id,type,c.rcx,vt);
}
void formReject(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    D id=static_cast<D>(c.rdi);
    if((id&0xff000000)!=0xff000000) return;
    bool duplicate=(c.rbx&0xff)!=0;
    U caller=get<U>(c.rsp+0x38),object=0;
    if(caller==imageBase+0x310BC2) object=get<U>(c.rsp+0x48);
    else if(caller==imageBase+0x3127CF) object=get<U>(c.rsp+0x58);
    else if(caller==imageBase+0x31367B) object=get<U>(c.rsp+0x50);
    if(!duplicate && c.rsi) object=c.rsi;
    D actual=0;bool matched=object && read(object+0x14,actual) && actual==id;
    D type=matched?get<unsigned char>(object+0x1A):0;
    U vt=matched?get<U>(object,unknown):unknown;
    if(matched) uTrack(object);
    auto x=engineContext(c,cetBase+0x5D6F1);
    uRecord(duplicate?"FORMID_DUPLICATE_REJECT":"FORMID_OWNED_REJECT",object,caller,matched?1:0,id,type,c.rbp,vt,&x,true);
}
void actorList(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    uActorList=c.rax;uActorPtr=c.r14;uActorEpoch=epoch.load();
    uActorId=get<D>(c.r14+0x14);
    if(!actorMatches(uActorPtr,uActorId)) {uActorPtr=0;uActorId=0;}
}
void effectList(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !c.rdi) return;
    D id=(uActorList==c.rbx && uActorEpoch==epoch.load())?uActorId:0;
    U actor=id?uActorPtr:0;
    U vt=get<U>(c.rdi,unknown);uTrack(c.rdi);
    auto x=engineContext(c,imageBase+0xB899E0);
    uRecord("EFFECT_LIST_REMOVE_PATH",c.rdi,imageBase+0xB899EA,actor,id,0,c.rbx,vt,&x,!imageAddress(vt));
}
void effectSample(const char* name,U object,U caller,U site,SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !object) return;
    U vt=get<U>(object,unknown);
    U refs=get<D>(object+8,D(-1));
    U spell=get<U>(object+0x48,unknown),effectItem=get<U>(object+0x50,unknown);
    D spellId=0;
    if(ptr(spell) && imageAddress(get<U>(spell))) spellId=get<D>(spell+0x14);
    uTrack(object);
    auto x=engineContext(c,imageBase+site);
    uRecord(name,object,caller,effectItem,spellId,0,refs,vt,&x,!imageAddress(vt));
    if(imageAddress(vt)) {
        U target=get<U>(object+0x58,unknown);
        D flags=get<D>(object+0x84,D(-1));
        D unique=get<std::uint16_t>(object+0x8C,0xffff);
        uRecord("EFFECT_METADATA",object,0,spell,spellId,unique,target,flags);
    }
}
void effectEnter(SafetyHookContext& c) {
    effectSample("EFFECT_CLEANUP_ENTER",c.rcx,get<U>(c.rsp),0xB759C0,c);
}
void effectDispatch(SafetyHookContext& c) {
    effectSample("EFFECT_BEFORE_VCALL",c.rbx,get<U>(c.rsp+0x28),0xB759E5,c);
}
void effectDestroy(SafetyHookContext& c) {
    effectSample("EFFECT_BASE_DTOR_PATH",c.rcx,get<U>(c.rsp+0x28),0xB73B06,c);
}
void combatString(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    U value=unknown;bool readable=read(c.rax,value);
    D hdr=D(-1);bool headerOk=readable && (!value || read(value+8,hdr));
    if(headerOk && value) uTrack(value);
    auto x=engineContext(c,imageBase+0xE690EA);
    uRecord(headerOk?"COMBAT_STRING_SOURCE":"COMBAT_STRING_INVALID",value,imageBase+0xE690F4,c.rbx,0,0,c.rax,hdr,&x,!headerOk);
}
void stringRelease(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !uWatched(c.rdx)) return;
    D hdr=get<D>(c.rdx+8,D(-1));
    uRecord("STRING_RELEASE_HEADER",c.rdx,imageBase+0x167D4E4,0,0,0,c.rsi,hdr);
}
void uInstall(const char* name,U a,std::initializer_list<unsigned char> sig,size_t len,SafetyHookMid*& storage,safetyhook::MidHookFn fn) {
    if(!executable(a)||!equalBytes(a,sig)) {
        std::fprintf(output,"UNIFIED_HOOK_SKIP %s reason=signature-mismatch\n",name);return;
    }
    auto h=SafetyHookMid::create(reinterpret_cast<void*>(a),fn,SafetyHookMid::StartDisabled);
    if(!h || h->original_bytes().size()!=len) {
        std::fprintf(output,"UNIFIED_HOOK_SKIP %s reason=relocation-length\n",name);return;
    }
    storage=new SafetyHookMid(std::move(*h));
    if(!storage->enable()) {delete storage;storage=nullptr;std::fprintf(output,"UNIFIED_HOOK_SKIP %s reason=enable-failed\n",name);return;}
    char loc[320]{};location(a,loc,sizeof(loc));
    std::fprintf(output,"UNIFIED_HOOK %s site=%s len=%zu\n",name,loc,len);
}
void uChain(const char* label,U a) {
    for(unsigned i=0;i<6 && a && executable(a);++i) {
        char where[320]{};location(a,where,sizeof(where));
        std::fprintf(output,"UNIFIED_CHAIN %s step=%u address=%s\n",label,i,where);
        U next=jumpTarget(a);if(!next||next==a) break;a=next;
    }
}
void installUnified() {
    std::fputs("UNIFIED: observations only; address matches may be historical; object samples do not establish ownership; bounded aggregation and stack samples; optional string release covers stock body only.\n",output);
    uChain("form_release",imageBase+0x2E6BA0);
    uChain("string_release",imageBase+0x167D4A0);
    uChain("effect_destructor",imageBase+0xB73AF0);
    cetBase=reinterpret_cast<U>(GetModuleHandleW(L"cetweaks.dll"));
    if(traceFormIDs && cetBase) {
        U target=imageBase+0x2E6BA0;
        for(unsigned i=0;i<6 && executable(target) && target!=cetBase+0x5D630;++i) {
            U next=jumpTarget(target);if(!next||next==target) break;target=next;
        }
        if(target==cetBase+0x5D630 && equalBytes(target,{0x48,0x89,0x6C,0x24,0x20,0x57,0x48,0x83,0xEC,0x30,0x8B,0xFA,0x48,0x8B,0xE9})
            && equalBytes(cetBase+0x5D6E6,{0xF0,0x0F,0xB1,0x4A,0x04,0xEB,0x04,0xF0,0xFF,0x4A,0x04})
            && equalBytes(cetBase+0x5D701,{0x48,0x0F,0x45,0xC8,0xF0,0xFF,0x01})) {
            uInstall("cetweaks_form_rejection",cetBase+0x5D6F1,{0x84,0xDB,0x48,0x8D,0x05,0x6E,0x92,0x4D,0x00,0x48,0x8D,0x0D,0xAB,0x92,0x4D,0x00},9,uForm,&formReject);
            if(traceFormRequests)
                uInstall("cetweaks_form_request",target,{0x48,0x89,0x6C,0x24,0x20,0x57,0x48,0x83,0xEC,0x30,0x8B,0xFA},5,uFormEntry,&formRequest);
        } else std::fputs("UNIFIED_HOOK_SKIP cetweaks_form_rejection reason=unknown-chain-or-build\n",output);
    }
    if(traceEffects) {
        uInstall("actor_effect_list",imageBase+0xC86346,{0x33,0xD2,0x48,0x8B,0xC8,0xE8,0x40,0x36,0xF0,0xFF},5,uActor,&actorList);
        uInstall("effect_list_remove",imageBase+0xB899E0,{0x48,0x8B,0x0D,0x21,0x5E,0x77,0x02,0x48,0x8B,0xD7},7,uList,&effectList);
        uInstall("effect_cleanup_entry",imageBase+0xB759C0,{0x40,0x53,0x48,0x83,0xEC,0x20,0x48,0x8B,0x05,0x33,0x17,0x57,0x02},6,uEffectIn,&effectEnter);
        uInstall("effect_before_dispatch",imageBase+0xB759E5,{0x48,0x8B,0x03,0x48,0x8B,0xCB,0xFF,0x90,0xA8,0,0,0},6,uEffectDispatch,&effectDispatch);
        uInstall("effect_base_dtor",imageBase+0xB73B06,{0x48,0x89,0x01,0x48,0x8B,0xD9,0x74,0x05},6,uEffectDtor,&effectDestroy);
    }
    if(traceCombatStrings)
        uInstall("combat_string_source",imageBase+0xE690EA,{0x48,0x8B,0xD0,0x48,0x8D,0x8B,0xC8,0,0,0,0xE8,0x87,0x32,0x81,0},10,uString,&combatString);
    if(traceStringRelease)
        uInstall("stock_string_release_header",imageBase+0x167D4E4,{0x8B,0x6A,0x08,0x4C,0x89,0x64,0x24,0x30,0x45,0x32,0xE4},8,uRelease,&stringRelease);
    std::fflush(output);
}
bool testUnified() {
    unifiedReset();
    const char* event="test";
    auto* a=uFind(event,0x1234,0x4321,0,0xff001234,0);
    if(!a) return false;
    a->count=2;
    if(uFind(event,0x1234,0x4321,0,0xff001234,0)!=a || a->count!=2) return false;
    auto* b=uFind(event,0x1234,0x4321,1,0xff001234,0);
    if(!b || b==a) return false;
    uTrack(0x123450);if(!uWatched(0x123450)) return false;
    unifiedReset();return !uWatched(0x123450) && !uRecordsUsed;
}
