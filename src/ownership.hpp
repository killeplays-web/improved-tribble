constexpr unsigned ownershipCapacity=16384;
struct OwnershipRow {
    const char* event{};
    U serial{},ep{},tick{},object{},other{},caller{},site{},manager{},link{},vt{};
    D tid{},id{},next{},flags{},type{};
};
std::array<OwnershipRow,ownershipCapacity> ownerBuffers[2]{};
SRWLOCK ownerLock=SRWLOCK_INIT;
unsigned ownerBuffer{},ownerCount{};
std::atomic<U> ownerSerial{},ownerSeen{},ownerBusy{},ownerFull{},ownerStale{},ownerPrinted{},ownerUnpaired{};
struct OwnerRelease {
    U ep{},manager{},object{},caller{},serial{};
    D id{};
};
struct OwnerMap {
    U ep{},frame{},out{},expected{},caller{},table{},serial{};
    D id{};
};
struct OwnerQueue {
    U ep{},manager{},slot{},object{},caller{},serial{};
    D id{},index{};
};
struct OwnerReuse {
    U ep{},frame{},manager{},serial{};
    D id{};
};
thread_local OwnerRelease ownerRelease{};
thread_local OwnerMap ownerMap{};
thread_local OwnerReuse ownerReuse{};
thread_local OwnerQueue ownerQueue{};
SafetyHookMid *ownerDeregHook{},*ownerSetHook{},*ownerMapInHook{},*ownerMapOutHook{},*ownerReleaseHook{},*ownerQueueHook{},*ownerAllocPopHook{},*ownerAllocSelectHook{},*ownerBindHook{},*ownerQueueConfirmHook{},*ownerInitHook{};
bool dynamicID(D id) {return (id&0xff000000u)==0xff000000u;}
U ownershipEmit(const char* event,U site,D id,D next,U object,U other,U caller,U manager,D flags,U link=0,bool header=false) {
    if(!traceOwnership || !active.load(std::memory_order_relaxed)) return 0;
    U ep=epoch.load(std::memory_order_acquire);
    OwnershipRow r{};
    r.event=event;r.ep=ep;r.tick=GetTickCount64();r.tid=GetCurrentThreadId();
    r.object=object;r.other=other;r.caller=caller;r.site=site;r.manager=manager;r.link=link;
    r.id=id;r.next=next;r.flags=flags;
    if(header && ptr(object)) {r.vt=get<U>(object);r.type=get<unsigned char>(object+0x1A);}
    ownerSeen.fetch_add(1,std::memory_order_relaxed);
    r.serial=ownerSerial.fetch_add(1,std::memory_order_relaxed)+1;
    if(!TryAcquireSRWLockExclusive(&ownerLock)) {ownerBusy.fetch_add(1,std::memory_order_relaxed);return 0;}
    if(!active.load(std::memory_order_relaxed)||ep!=epoch.load(std::memory_order_relaxed)) {
        ownerStale.fetch_add(1,std::memory_order_relaxed);ReleaseSRWLockExclusive(&ownerLock);return 0;
    }
    if(ownerCount==ownershipCapacity) {ownerFull.fetch_add(1,std::memory_order_relaxed);ReleaseSRWLockExclusive(&ownerLock);return 0;}
    ownerBuffers[ownerBuffer][ownerCount++]=r;
    ReleaseSRWLockExclusive(&ownerLock);
    return r.serial;
}
void ownershipFlush() {
    if(!traceOwnership || !output) return;
    if(!TryAcquireSRWLockExclusive(&ownerLock)) return;
    unsigned old=ownerBuffer,n=ownerCount;
    ownerBuffer^=1;ownerCount=0;
    ReleaseSRWLockExclusive(&ownerLock);
    for(unsigned i=0;i<n;++i) {
        const auto& r=ownerBuffers[old][i];
        char caller[320]{},site[320]{},vt[320]{};
        location(r.caller,caller,sizeof(caller));location(r.site,site,sizeof(site));location(r.vt,vt,sizeof(vt));
        std::fprintf(output,"FORM_OWNER seq=%llu epoch=%llu tick=%llu tid=%u event=%s id=%08X next=%08X object=%016llX other=%016llX caller=%s site=%s manager=%016llX flags=%08X type=%u vt=%s link=%llu\n",
            r.serial,r.ep,r.tick,r.tid,r.event,r.id,r.next,r.object,r.other,caller,site,r.manager,r.flags,r.type,vt,r.link);
    }
    ownerPrinted.fetch_add(n,std::memory_order_relaxed);
    std::fprintf(output,"FORM_OWNER_COVERAGE epoch=%llu seen=%llu printed=%llu contention=%llu full=%llu stale=%llu unpaired=%llu capacity=%u\n",
        epoch.load(),ownerSeen.load(),ownerPrinted.load(),ownerBusy.load(),ownerFull.load(),ownerStale.load(),ownerUnpaired.load(),ownershipCapacity);
}
void ownershipDereg(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    D id=get<D>(c.rbp+0x14);
    if(dynamicID(id)) ownershipEmit("DEREG_ENTER",imageBase+0x312694,id,0,c.rbp,0,get<U>(c.rsp+0x48),0,get<D>(c.rbp+0x10),0,true);
}
void ownershipSet(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    D old=get<D>(c.rcx+0x14),next=static_cast<D>(c.rdx);
    if(dynamicID(old)||dynamicID(next)) ownershipEmit("SET_ENTER",imageBase+0x3135E0,old,next,c.rcx,0,get<U>(c.rsp+0x48),0,static_cast<D>(c.r8&0xff),0,true);
}
void ownershipMapIn(SafetyHookContext& c) {
    ownerMap={};
    if(!active.load(std::memory_order_relaxed) || c.rcx!=get<U>(imageBase+0x30EBEC8) || !ptr(c.r8)) return;
    D id=get<D>(c.rdx);
    if(!dynamicID(id)) return;
    U caller=get<U>(c.rsp),expected=0;
    if(caller==imageBase+0x313656 || caller==imageBase+0x31277D) {
        U candidate=c.rdx-0x14;
        if(ptr(candidate) && get<D>(candidate+0x14)==id) expected=candidate;
    }
    U serial=ownershipEmit("MAP_REMOVE_REQUEST",imageBase+0x315A70,id,0,expected,0,caller,c.rcx,0);
    ownerMap={epoch.load(),c.rsp,c.r8,expected,caller,c.rcx,serial,id};
}
void ownershipMapOut(SafetyHookContext& c) {
    auto m=ownerMap;ownerMap={};
    if(!m.frame || !active.load(std::memory_order_relaxed) || m.ep!=epoch.load()) return;
    if(c.rsp+0x28!=m.frame || c.r14!=m.out || c.rbx!=m.table) {ownerUnpaired.fetch_add(1,std::memory_order_relaxed);return;}
    bool success=(c.rsi&0xff)!=0;
    U removed=0;bool readable=!success || read(m.out,removed);
    const char* event=!readable?"MAP_REMOVE_UNREADABLE":!success?"MAP_REMOVE_MISS":m.expected && removed && removed!=m.expected?"MAP_REMOVE_OTHER_OWNER":"MAP_REMOVE_OK";
    ownershipEmit(event,imageBase+0x315B58,m.id,0,m.expected,removed,m.caller,m.table,success?1u:0u,m.serial);
}
U ownershipReleaseSite{};
void ownershipReleaseRequest(SafetyHookContext& c) {
    ownerRelease={};ownerQueue={};
    if(!active.load(std::memory_order_relaxed)) return;
    D id=static_cast<D>(c.rdx);
    if(!dynamicID(id)) return;
    U caller=get<U>(c.rsp),object=0;
    if(caller==imageBase+0x310BC2) object=c.rsi;
    else if(caller==imageBase+0x3127CF) object=c.rbp;
    else if(caller==imageBase+0x31367B) object=c.r14;
    if(!ptr(object)||get<D>(object+0x14)!=id) object=0;
    U serial=ownershipEmit("RELEASE_REQUEST",ownershipReleaseSite,id,0,object,0,caller,c.rcx,0,0,true);
    ownerRelease={epoch.load(),c.rcx,object,caller,serial,id};
    if(object) {
        auto type=get<unsigned char>(object+0x1A);
        U vt=get<U>(object);
        if((type==0x40 || type==0x41) && imageAddress(vt)) {
            U base=get<U>(object+0xE0),cell=get<U>(object+0xB8);
            ownershipEmit("REF_METADATA_AT_RELEASE",ownershipReleaseSite,id,uFormId(base),object,base,caller,cell,uFormId(cell),serial,true);
        }
    }
}
void ownershipReject(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    D id=static_cast<D>(c.rdi);
    if(!dynamicID(id)) return;
    U caller=get<U>(c.rsp+0x38);
    bool matched=ownerRelease.ep==epoch.load() && ownerRelease.id==id && ownerRelease.manager==c.rbp && ownerRelease.caller==caller;
    bool duplicate=(c.rbx&0xff)!=0;
    ownershipEmit(duplicate?"RELEASE_DUPLICATE_REJECT":"RELEASE_OWNED_REJECT",cetBase+0x5D6F1,id,0,matched?ownerRelease.object:0,duplicate?0:c.rsi,caller,c.rbp,0,matched?ownerRelease.serial:0);
    if(!matched) ownerUnpaired.fetch_add(1,std::memory_order_relaxed);
    ownerRelease={};
}
void ownershipQueue(SafetyHookContext& c) {
    ownerQueue={};
    if(!active.load(std::memory_order_relaxed) || get<U>(c.rsp+0x38)!=imageBase+0x2E6BFE) return;
    D id=get<D>(c.rdi);
    if(!dynamicID(id)) return;
    U manager=c.rbx-0xff8;
    if(!ptr(manager) || manager!=get<U>(imageBase+0x30E7100)) return;
    bool matched=ownerRelease.ep==epoch.load() && ownerRelease.id==id && ownerRelease.manager==manager;
    U slot=c.rcx+static_cast<U>(static_cast<D>(c.rdx))*4;
    U object=matched?ownerRelease.object:0,caller=matched?ownerRelease.caller:0;
    U serial=ownershipEmit("REUSE_QUEUE_WRITE_PATH",imageBase+0x29F893,id,0,object,slot,caller,manager,static_cast<D>(c.rax),matched?ownerRelease.serial:0);
    ownerQueue={epoch.load(),manager,slot,object,caller,serial,id,static_cast<D>(c.rax)};
    if(!matched) ownerUnpaired.fetch_add(1,std::memory_order_relaxed);
    ownerRelease={};
}
void ownershipQueueConfirm(SafetyHookContext& c) {
    auto q=ownerQueue;ownerQueue={};
    if(!active.load(std::memory_order_relaxed)) return;
    D id=get<D>(c.rsp+0x38);
    if(!dynamicID(id)) return;
    bool matched=q.ep==epoch.load() && q.manager==c.rbx && q.id==id;
    if(!matched) {
        ownershipEmit("REUSE_APPEND_UNPAIRED",imageBase+0x2E6BFE,id,0,0,0,get<U>(c.rsp+0x28),c.rbx,0);
        ownerUnpaired.fetch_add(1,std::memory_order_relaxed);
        return;
    }
    U array=get<U>(c.rbx+0xff8);
    D count=get<D>(c.rbx+0x1008),value=0;
    bool confirmed=ptr(array,4) && q.index<count && q.slot==array+U(q.index)*4 && read(q.slot,value) && value==id;
    ownershipEmit(confirmed?"REUSE_QUEUE_CONFIRMED":"REUSE_QUEUE_NOT_CONFIRMED",imageBase+0x2E6BFE,id,0,q.object,q.slot,q.caller,c.rbx,count,q.serial);
}
void ownershipAllocPop(SafetyHookContext& c) {
    ownerReuse={};
    if(!active.load(std::memory_order_relaxed)) return;
    D id=static_cast<D>(c.rsi);
    if(!dynamicID(id)) return;
    U caller=get<U>(c.rsp+0x28);
    U serial=ownershipEmit("REUSE_POP_PATH",imageBase+0x2E6CD0,id,0,0,0,caller,c.rdi,0);
    ownerReuse={epoch.load(),c.rsp,c.rdi,serial,id};
}
void ownershipAllocSelect(SafetyHookContext& c) {
    auto r=ownerReuse;ownerReuse={};
    if(!active.load(std::memory_order_relaxed)) return;
    D id=static_cast<D>(c.rsi);
    if(!dynamicID(id)) return;
    bool reused=r.ep==epoch.load() && r.frame==c.rsp && r.manager==c.rdi && r.id==id;
    ownershipEmit("ID_SELECTED",imageBase+0x2E6D71,id,0,0,0,get<U>(c.rsp+0x28),c.rdi,reused?1u:0u,reused?r.serial:0);
}
void ownershipBind(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    U map=get<U>(imageBase+0x30EBEC8);
    if(!map || c.rbx!=map+8) return;
    D id=get<D>(c.r15);
    if(!dynamicID(id)) return;
    U object=get<U>(c.rbp);
    ownershipEmit("MAP_BIND_COMPLETE",imageBase+0x314C19,id,0,object,0,get<U>(c.rsp+0x58),map,0,0,true);
}
bool ownerUnwindOne(CONTEXT& c) {
    DWORD64 base{};auto* f=RtlLookupFunctionEntry(c.Rip,&base,nullptr);U old=c.Rsp;
    if(f) {
        PVOID h{};DWORD64 frame{};
        __try {RtlVirtualUnwind(UNW_FLAG_NHANDLER,base,c.Rip,f,&c,&h,&frame,nullptr);}
        __except(EXCEPTION_EXECUTE_HANDLER) {return false;}
    } else {c.Rip=get<U>(c.Rsp);c.Rsp+=8;}
    return c.Rsp>old && c.Rsp-old<0x100000 && executable(c.Rip);
}
void ownershipInit(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    D id=static_cast<D>(c.rax);
    if(!dynamicID(id)) return;
    U direct=get<U>(c.rsp+0x58);
    U serial=ownershipEmit("FORM_INIT_ID_PATH",imageBase+0x310AA2,id,0,c.rsi,0,direct,0,0,0,true);
    if(!serial) return;
    CONTEXT x=engineContext(c,imageBase+0x310AA2);
    for(unsigned i=0;i<5 && ownerUnwindOne(x);++i)
        ownershipEmit("FORM_INIT_FRAME",imageBase+0x310AA2,id,0,c.rsi,0,x.Rip,0,i,serial);
}
void installOwnership() {
    if(!traceOwnership) return;
    std::fputs("FORM_OWNER: dynamic IDs only; bounded nonblocking queue; seq is observation order, not ownership generation; link pairs same-thread release/queue or reuse-pop/selection; flags SET_ENTER=release argument, MAP_REMOVE=success, ID_SELECTED=observed reuse pop; other=removed owner or rejection owner; write/pop PATH denotes impending operation, not return; missing hooks/drops invalidate negative conclusions.\n",output);
    printSite("owner_deregister_entry_bytes",imageBase+0x312680);
    printSite("owner_set_entry_bytes",imageBase+0x3135D0);
    uInstall("owner_deregister_body",imageBase+0x312694,{0x8B,0x15,0x7E,0x09,0xB6,0x03,0xB9,0xC0,0x09,0,0},6,ownerDeregHook,&ownershipDereg);
    uInstall("owner_set_body",imageBase+0x3135E0,{0x44,0x8B,0x0D,0x31,0xFA,0xB5,0x03,0x4C,0x8B,0xF1},7,ownerSetHook,&ownershipSet);
    uInstall("owner_form_init_id",imageBase+0x310AA2,{0x89,0x46,0x14,0x48,0x8B,0x05,0x54,0x66,0xDD,0x02},10,ownerInitHook,&ownershipInit);
    uInstall("owner_map_remove_entry",imageBase+0x315A70,{0x48,0x89,0x5C,0x24,0x10,0x48,0x89,0x74,0x24,0x18,0x48,0x89,0x7C,0x24,0x20},5,ownerMapInHook,&ownershipMapIn);
    if(ownerMapInHook) uInstall("owner_map_remove_result",imageBase+0x315B58,{0x48,0x8B,0x5C,0x24,0x38,0x40,0x0F,0xB6,0xC6,0x48,0x8B,0x74,0x24,0x40},5,ownerMapOutHook,&ownershipMapOut);
    U release=imageBase+0x2E6BA0;
    for(unsigned i=0;i<6;++i) {U next=jumpTarget(release);if(!next||next==release||!executable(next)) break;release=next;}
    ownershipReleaseSite=release;
    if(cetBase && release==cetBase+0x5D630)
        uInstall("owner_release_request_cet",release,{0x48,0x89,0x6C,0x24,0x20,0x57,0x48,0x83,0xEC,0x30,0x8B,0xFA,0x48,0x8B,0xE9},5,ownerReleaseHook,&ownershipReleaseRequest);
    else if(release==imageBase+0x2E6BA0)
        uInstall("owner_release_request_stock",release,{0x85,0xD2,0x0F,0x84,0x86,0,0,0,0x89,0x54,0x24,0x10},8,ownerReleaseHook,&ownershipReleaseRequest);
    else {printSite("owner_release_unknown_chain",release);std::fputs("UNIFIED_HOOK_SKIP owner_release_request reason=unknown-chain\n",output);}
    uInstall("owner_reuse_write",imageBase+0x29F893,{0x4C,0x8D,0x04,0x91,0x8B,0x0F,0x41,0x89,0x08,0x48,0x8B,0x5C,0x24,0x40},6,ownerQueueHook,&ownershipQueue);
    uInstall("owner_reuse_confirm",imageBase+0x2E6BFE,{0x8B,0x05,0xF8,0x45,0xE0,0x02,0x8D,0x48,0xFF,0x85,0xC9},6,ownerQueueConfirmHook,&ownershipQueueConfirm);
    uChain("owner_id_allocate",imageBase+0x2E6C40);
    uInstall("owner_reuse_pop",imageBase+0x2E6CD0,{0xFF,0x8F,0x08,0x10,0,0,0x8B,0x87,0x08,0x10,0,0,0x85,0xF6},6,ownerAllocPopHook,&ownershipAllocPop);
    uInstall("owner_id_selected",imageBase+0x2E6D71,{0x8B,0x05,0x85,0x44,0xE0,0x02,0x48,0x8B,0x7C,0x24,0x38},6,ownerAllocSelectHook,&ownershipAllocSelect);
    uInstall("owner_map_bind_complete",imageBase+0x314C19,{0x48,0x8B,0x5C,0x24,0x68,0xB0,0x01,0x48,0x8B,0x6C,0x24,0x70},5,ownerBindHook,&ownershipBind);
    std::fflush(output);
}
bool testOwnership() {
    if(!dynamicID(0xFF001234)||dynamicID(0x06001234)||dynamicID(0)) return false;
    active.store(true);
    U a=ownershipEmit("TEST_REQUEST",1,0xff001234,0,0x123450,0,2,3,0);
    U b=ownershipEmit("TEST_QUEUE",4,0xff001234,0,0x123450,0,2,3,0,a);
    active.store(false);
    bool ok=a && b>a && ownerCount==2 && ownerBuffers[ownerBuffer][1].link==a && ownerBuffers[ownerBuffer][0].object==0x123450;
    ownerCount=0;return ok;
}
