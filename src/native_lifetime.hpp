constexpr unsigned nativeSlots=8192,nativeCapacity=8192;
struct NativeTrack {U object{},ep{},gen{};D state{};};
struct NativeRow {
    const char* event{};
    U seq{},ep{},tick{},object{},caller{},site{},gen{},vt{},target{},spell{},aux{},link{};
    D tid{},state{},refs{},header{},flags{};
};
std::array<NativeTrack,nativeSlots> nativeTracks{};
std::array<std::atomic<U>,nativeSlots> nativeFilter{};
std::array<NativeRow,nativeCapacity> nativeRows[2]{};
SRWLOCK nativeLock=SRWLOCK_INIT;
unsigned nativeBuffer{},nativeCount{};
U nativeGeneration{},nativeSequence{},nativeEvicted{},nativePrinted{};
std::atomic<U> nativeSeen{},nativeBusy{},nativeFull{},nativeStale{},nativeUnknown{};
U nativeVoltek{};
SafetyHookMid *nativeAllocProbe{},*nativeCtorProbe{},*nativeDtorProbe{},*nativeBeforeStopProbe{},*nativeAfterStopProbe{},*nativeRefProbe{},*nativeVoltekSmallProbe{},*nativeVoltekLargeProbe{};
unsigned nativeIndex(U a) {return unsigned(((a>>4)^(a>>19)^(a>>34))*0x9e3779b97f4a7c15ULL>>51);}
bool nativeWatching(U a) {
    return traceNativeLifetime && a && active.load(std::memory_order_relaxed) && nativeFilter[nativeIndex(a)].load(std::memory_order_acquire)==a;
}
D nativeHeader(U a) {
    if(!ptr(a)||a<0x10010 || get<D>(a-0x10)!=0xDADAFEAD) return D(-1);
    D f=get<unsigned char>(a-2,0xff),i=get<unsigned char>(a-1,0xff);
    return f|(i<<8);
}
U nativeEvent(const char* name,U a,U caller,U site,U aux=0,U link=0,D action=0,bool capture=true,bool admit=false) {
    if(!traceNativeLifetime||!active.load(std::memory_order_relaxed)||!ptr(a)) return 0;
    U ep=epoch.load(std::memory_order_acquire);
    U vt=capture?get<U>(a,unknown):unknown;
    if(!admit && !nativeWatching(a) && vt!=imageBase+0x254BA18) return 0;
    NativeRow r{};
    r.event=name;r.ep=ep;r.tick=GetTickCount64();r.tid=GetCurrentThreadId();r.object=a;r.caller=caller;r.site=site;r.aux=aux;r.link=link;
    r.vt=vt;r.header=nativeHeader(a);r.refs=D(-1);
    if(capture) {
        r.refs=get<D>(a+8,D(-1));
        r.target=get<U>(a+0x58,unknown);r.spell=get<U>(a+0x48,unknown);
        r.flags=get<D>(a+0x84,D(-1));
    }
    nativeSeen.fetch_add(1,std::memory_order_relaxed);
    if(!TryAcquireSRWLockExclusive(&nativeLock)) {nativeBusy.fetch_add(1,std::memory_order_relaxed);return 0;}
    if(!active.load(std::memory_order_relaxed)||ep!=epoch.load()) {
        nativeStale.fetch_add(1,std::memory_order_relaxed);ReleaseSRWLockExclusive(&nativeLock);return 0;
    }
    auto idx=nativeIndex(a);auto& t=nativeTracks[idx];
    if(action==1 || (action==5 && t.object==a && t.ep==ep)) {
        if(t.object && t.object!=a && t.ep==ep) ++nativeEvicted;
        t={a,ep,++nativeGeneration,action};
        nativeFilter[idx].store(a,std::memory_order_release);
    } else if(t.object!=a || t.ep!=ep) {
        if(action==2 || (vt==imageBase+0x254BA18 && action==0)) {
            if(t.object && t.ep==ep) ++nativeEvicted;
            t={a,ep,++nativeGeneration,0};
            nativeFilter[idx].store(a,std::memory_order_release);
        }
    }
    if(t.object==a && t.ep==ep) {
        r.gen=t.gen;
        if(action && action!=1 && action!=5) {
            if(!link || link==t.gen) t.state=action;
        }
        r.state=t.state;
    } else nativeUnknown.fetch_add(1,std::memory_order_relaxed);
    r.seq=++nativeSequence;
    if(nativeCount<nativeCapacity) nativeRows[nativeBuffer][nativeCount++]=r;
    else nativeFull.fetch_add(1,std::memory_order_relaxed);
    ReleaseSRWLockExclusive(&nativeLock);
    return r.gen;
}
void nativeFlush() {
    if(!traceNativeLifetime||!output||!TryAcquireSRWLockExclusive(&nativeLock)) return;
    unsigned old=nativeBuffer,n=nativeCount;
    nativeBuffer^=1;nativeCount=0;
    U ev=nativeEvicted;
    ReleaseSRWLockExclusive(&nativeLock);
    for(unsigned i=0;i<n;++i) {
        const auto& r=nativeRows[old][i];
        char caller[320]{},site[320]{},vt[320]{};
        location(r.caller,caller,sizeof(caller));location(r.site,site,sizeof(site));location(r.vt,vt,sizeof(vt));
        std::fprintf(output,"NATIVE_LIFE seq=%llu epoch=%llu tick=%llu tid=%u event=%s object=%016llX caller=%s site=%s gen=%llu state=%u vt=%s rawvt=%016llX refs=%u target=%016llX spell=%016llX header=%08X flags=%08X aux=%016llX link=%llu\n",
            r.seq,r.ep,r.tick,r.tid,r.event,r.object,caller,site,r.gen,r.state,vt,r.vt,r.refs,r.target,r.spell,r.header,r.flags,r.aux,r.link);
    }
    nativePrinted+=n;
    std::fprintf(output,"NATIVE_LIFE_COVERAGE epoch=%llu seen=%llu printed=%llu contention=%llu full=%llu stale=%llu unknown_generation=%llu ledger_evictions=%llu\n",
        epoch.load(),nativeSeen.load(),nativePrinted,nativeBusy.load(),nativeFull.load(),nativeStale.load(),nativeUnknown.load(),ev);
}
U nativeFreeBegin(U a,U caller) {
    if(!nativeWatching(a)) return 0;
    return nativeEvent("FREE_REQUEST",a,caller,heapFreeTarget);
}
void nativeFreeEnd(U a,U caller,U gen) {
    nativeEvent("FREE_RETURN_NOT_PROOF",a,caller,heapFreeTarget,0,gen,0,false,true);
}
void nativeAllocReuse(U a,U caller,U size) {
    if(nativeWatching(a)) nativeEvent("ALLOCATOR_ADDRESS_REUSED",a,caller,heapAllocTarget,size,0,5,false,true);
}
void nativeAlloc(SafetyHookContext& c) {
    if(c.rax) nativeEvent("SCRIPT_ALLOC_RETURN",c.rax,imageBase+0xB96AF3,imageBase+0xB96AF8,0xa8,0,1,false,true);
}
void nativeCtor(SafetyHookContext& c) {
    nativeEvent("SCRIPT_VTABLE_INSTALLED",c.rsi,imageBase+0xB96B0C,imageBase+0xB96B23,0,0,2,true,true);
}
void nativeDtor(SafetyHookContext& c) {
    nativeEvent("SCRIPT_DTOR_ENTRY",c.rcx,get<U>(c.rsp),imageBase+0xB97080,c.rdx,0,3,true,true);
}
void nativeBeforeStop(SafetyHookContext& c) {
    nativeEvent("STOP_HIT_EFFECTS_PRECHECK",c.rbx,get<U>(c.rsp+0x28),imageBase+0xB759D0);
}
void nativeAfterStop(SafetyHookContext& c) {
    nativeEvent("STOP_HIT_EFFECTS_RETURN",c.rbx,get<U>(c.rsp+0x28),imageBase+0xB759DE);
}
void nativeRef(SafetyHookContext& c) {
    nativeEvent("CLEANUP_REF_INC_PATH",c.rdx,get<U>(c.rsp+0xa8),imageBase+0xC490AC);
}
void nativeVoltekSmall(SafetyHookContext& c) {
    U a=c.rbx+0x10;
    if(nativeWatching(a) && get<D>(c.rbx)==0xDADAFEAD)
        nativeEvent("VOLTEK_FREE_CAS_SMALL_SUCCESS",a,0,nativeVoltek+0x20C241,c.rdx&0xff,0,4,true,true);
}
void nativeVoltekLarge(SafetyHookContext& c) {
    U a=c.rbx+0x10;
    if(nativeWatching(a) && get<D>(c.rbx)==0xDADAFEAD)
        nativeEvent("VOLTEK_FREE_CAS_LARGE_SUCCESS",a,0,nativeVoltek+0x20C162,2,0,4,true,true);
}
void nativeCombat(SafetyHookContext& c) {
    if(!traceNativeLifetime||!active.load(std::memory_order_relaxed)) return;
    U source=get<U>(c.rbx+0xb8),value=get<U>(c.rax,unknown);
    if(!ptr(source)) return;
    nativeEvent("COMBAT_SOURCE_SNAPSHOT",source,get<U>(c.rsp+0x48),imageBase+0xE690EA,value,c.rax,0,false,true);
}
void installNativeLifetime() {
    if(!traceNativeLifetime) return;
    std::fputs("NATIVE_LIFE: ScriptEffect allocation and vtable/cleanup snapshots; gen=observed address generation, state 0 unknown/1 script allocation/2 vtable installed/3 destructor entered/4 observed Voltek CAS success/5 allocator reused address; free return alone not proof; header low byte sampled flags, next byte size index, FFFFFFFF unknown; combat aux=source string value link=source field address; snapshots are not atomic or writer attribution; bounded loss reported.\n",output);
    uInstall("native_script_alloc",imageBase+0xB96AF8,{0x48,0x8B,0xF0,0x48,0x85,0xC0,0x74,0x38},6,nativeAllocProbe,&nativeAlloc);
    uInstall("native_script_vtable",imageBase+0xB96B23,{0x48,0x89,0x86,0x98,0,0,0,0x48,0x8B,0xC6},7,nativeCtorProbe,&nativeCtor);
    uInstall("native_script_dtor",imageBase+0xB97080,{0x48,0x89,0x5C,0x24,8,0x57,0x48,0x83,0xEC,0x20},5,nativeDtorProbe,&nativeDtor);
    uInstall("native_before_stop",imageBase+0xB759D0,{0x80,0xB8,0x15,0x10,0,0,0,0x75,0x20},7,nativeBeforeStopProbe,&nativeBeforeStop);
    uInstall("native_after_stop",imageBase+0xB759DE,{0x48,0x83,0x7B,0x58,0,0x74,0x14},5,nativeAfterStopProbe,&nativeAfterStop);
    uInstall("native_ref_increment",imageBase+0xC490AC,{0xF0,0xFF,0x42,8,0x33,0xD2,0x48,0x8D,0x4C,0x24,0x20},6,nativeRefProbe,&nativeRef);
    nativeVoltek=reinterpret_cast<U>(GetModuleHandleW(L"Addictol.dll"));
    if(nativeVoltek && equalBytes(nativeVoltek+0x20C236,{0xF0,0x0F,0xB0,0x4B,0x0E,0x0F,0x85,0xBF,0xFE,0xFF,0xFF})) {
        uInstall("native_voltek_small_cas_success",nativeVoltek+0x20C241,{0x84,0xD2,0x0F,0x84,0xB7,0xFE,0xFF,0xFF},8,nativeVoltekSmallProbe,&nativeVoltekSmall);
    } else std::fputs("UNIFIED_HOOK_SKIP native_voltek_small_cas_success reason=signature-mismatch\n",output);
    if(nativeVoltek && equalBytes(nativeVoltek+0x20C15B,{0xF0,0x0F,0xB0,0x4B,0x0E,0x75,0x9E})) {
        uInstall("native_voltek_large_cas_success",nativeVoltek+0x20C162,{0x4C,0x8D,0x87,0x20,0x24,0,0},7,nativeVoltekLargeProbe,&nativeVoltekLarge);
    } else std::fputs("UNIFIED_HOOK_SKIP native_voltek_large_cas_success reason=signature-mismatch\n",output);
    std::fflush(output);
}
bool testNativeLifetime() {
    alignas(16) std::array<unsigned char,0xC0> bytes{};
    U a=reinterpret_cast<U>(bytes.data()+0x10);
    D magic=0xDADAFEAD;std::memcpy(bytes.data(),&magic,4);
    bytes[14]=1;bytes[15]=7;
    active.store(true);
    U g=nativeEvent("TEST_ALLOC",a,0,0,0,0,1,false,true);
    U c=nativeEvent("TEST_CTOR",a,0,0,0,0,2,false,true);
    U f=nativeEvent("TEST_FREE",a,0,0,0,0,4,false,true);
    U r=nativeEvent("TEST_REUSE",a,0,0,0,0,5,false,true);
    active.store(false);
    bool ok=g && c==g && f==g && r!=g && nativeHeader(a)==0x701 && nativeCount==4 && nativeRows[nativeBuffer][2].state==4 && nativeRows[nativeBuffer][3].state==5;
    nativeCount=0;return ok;
}
