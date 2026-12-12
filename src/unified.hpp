bool traceFormIDs=true,traceEffects=true,traceCombatStrings=true,traceStringRelease=false,traceFormRequests=false,traceProjectiles=true,traceGenerations=true;
D effectSampleDivisor=64;
bool equalBytes(U,std::initializer_list<unsigned char>);
bool executable(U);
U jumpTarget(U);
void printSite(const char*,U);
constexpr unsigned uLaneCount=7,uLaneSlots=2048,uSlots=uLaneCount*uLaneSlots,uWatchSlots=16384;
enum ULane : unsigned { criticalLane, formLane, projectileLane, effectLane, heapLane, stringLane, weaponLane };
constexpr std::array<const char*,uLaneCount> laneNames{"critical","form","projectile","effect","heap","string","weapon"};
constexpr std::array<unsigned,uLaneCount> laneBudgets{128,256,64,24,48,32,32};
constexpr std::array<unsigned,uLaneCount> stackBudgets{16,16,4,2,0,4,2};
struct LaneStats { U seen{},lost{},evicted{},unreported{},emitted{},window{}; unsigned lines{},stacks{},cursor{},replays{}; };
std::array<LaneStats,uLaneCount> lanes{};
std::array<std::atomic<U>,uLaneCount> laneDrops{};
ULane eventLane(const char* e) {
    if(std::strstr(e,"INVALID") || std::strstr(e,"SUSPECT")) return criticalLane;
    if(!std::strncmp(e,"FORMID_",7) || !std::strncmp(e,"TRACKED_FORMID",14)) return formLane;
    if(!std::strncmp(e,"PROJECTILE_",11)) return projectileLane;
    if(!std::strncmp(e,"EFFECT_",7)) return effectLane;
    if(!std::strncmp(e,"U_",2)) return heapLane;
    if(std::strstr(e,"STRING")) return stringLane;
    return weaponLane;
}
bool effectDetailed(U a);
struct URecord {
    const char* event{};
    U object{},caller{},key{},count{},reported{},first{},last{},aux{},header{},gen{},launch{},serial{};
    D id{},tid{},type{}; unsigned state{};
};
std::array<URecord,uSlots> uRecords{};
std::array<std::atomic<U>,uWatchSlots> uWatch{};
std::atomic<U> uDropped{},uWatchEvicted{},uTotal{};
U uFull{},uStackCount{},uRecordsUsed{},uSerial{},uGeneration{},uLaunch{},uLedgerEvicted{},uRecordEvicted{};
enum class GAction : unsigned { sample, construct, launch, destruct, freeEnter, freeReturn, allocate };
struct GRecord { U address{},gen{},launch{},last{}; unsigned state{}; };
struct Recent { const char* event{}; U object{},caller{},key{},aux{},header{},gen{},launch{},tick{},serial{}; D id{},type{},tid{}; unsigned state{}; };
constexpr unsigned recentDepth=12;
struct RecentObject { U address{};unsigned next{},count{};std::array<Recent,recentDepth> events{}; };
std::array<RecentObject,uWatchSlots> recentObjects{};
U recentEvictions{},replayRows{},replayOmitted{};

std::array<GRecord,uWatchSlots> uLedger{};
struct GStamp { U gen{},launch{}; unsigned state{}; };
unsigned uIndex(U,unsigned);
GStamp generationStep(U address,GAction action,U expected=0) {
    if(!traceGenerations || !ptr(address)) return {};
    auto& g=uLedger[uIndex(address,uWatchSlots-1)];
    if(g.address!=address) {
        if(action==GAction::freeReturn) return {expected,0,0};
        if(g.address) ++uLedgerEvicted;
        g={address,++uGeneration,0,0,0};
    }
    if(action==GAction::freeReturn && expected!=g.gen) return {expected,0,0};
    if(action==GAction::allocate) {g.gen=++uGeneration;g.launch=0;g.state=1;}
    else if(action==GAction::construct) {
        if(g.state!=1) {g.gen=++uGeneration;g.launch=0;}
        g.state=2;
    } else if(action==GAction::launch) {g.launch=++uLaunch;}
    else if(action==GAction::destruct) g.state=3;
    else if(action==GAction::freeEnter) g.state=4;
    else if(action==GAction::freeReturn) g.state=5;
    g.last=++uSerial;
    return {g.gen,g.launch,g.state};
}
U cetBase{};
SafetyHookMid* uForm{},*uFormEntry{},*uList{},*uActor{},*uEffectIn{},*uEffectDispatch{},*uEffectDtor{},*uString{},*uRelease{},*uProjectileCtor{},*uProjectileCtor2{},*uProjectileLaunch{},*uProjectileComplete{},*uProjectileKill{},*uProjectileDtor{},*uEffectCtor{},*uIdAssign{};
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
bool effectDetailed(U a) {
    return ptr(a) && (uIndex(a,0xffffu)&(effectSampleDivisor-1))==0;
}
URecord* uFind(const char* event,U object,U caller,U key,D id,D type,U gen=0,U launch=0) {
    auto lane=eventLane(event);auto& stats=lanes[lane];
    unsigned start=uIndex(object^(caller<<1)^(key<<3)^id^type^gen^(launch<<7)^reinterpret_cast<U>(event),uLaneSlots-1);
    URecord* victim=nullptr;
    for(unsigned i=0;i<64;++i) {
        auto& r=uRecords[unsigned(lane)*uLaneSlots+((start+i)&(uLaneSlots-1))];
        if(!r.event) {
            r.event=event;r.object=object;r.caller=caller;r.key=key;r.id=id;r.type=type;r.gen=gen;r.launch=launch;
            ++uRecordsUsed;return &r;
        }
        if(r.event==event && r.object==object && r.caller==caller && r.key==key && r.id==id && r.type==type && r.gen==gen && r.launch==launch) return &r;
        if((r.count==r.reported || lane>=projectileLane) && (!victim || (r.count==r.reported && victim->count!=victim->reported) || ((r.count==r.reported)==(victim->count==victim->reported) && r.last<victim->last))) victim=&r;
    }
    if(victim) {
        ++uRecordEvicted;++stats.evicted;stats.unreported+=victim->count-victim->reported;*victim={};victim->event=event;victim->object=object;victim->caller=caller;victim->key=key;victim->id=id;victim->type=type;victim->gen=gen;victim->launch=launch;
        return victim;
    }
    return nullptr;
}
void rollLane(ULane lane,U now) {
    auto& l=lanes[lane];
    U window=now/5000;
    if(l.window!=window) {l.window=window;l.lines=0;l.stacks=0;l.replays=0;}
}
bool canEmit(ULane lane,U now) {
    rollLane(lane,now);return lanes[lane].lines<laneBudgets[lane];
}
bool uEmit(URecord& r) {
    auto lane=eventLane(r.event);U now=GetTickCount64();
    if(!output || !canEmit(lane,now)) return false;
    char caller[320]{};
    location(r.caller,caller,sizeof(caller));
    std::fprintf(output,"UNIFIED tick=%llu epoch=%llu event=%s id=%08lX object=%016llX caller=%s key=%016llX type=%lu aux=%016llX header=%016llX count=%llu delta=%llu first=%llu last=%llu last_tid=%lu generation=%llu launch=%llu serial=%llu generation_state=%u\n",
        GetTickCount64(),epoch.load(),r.event,static_cast<unsigned long>(r.id),r.object,caller,r.key,static_cast<unsigned long>(r.type),r.aux,r.header,r.count,r.count-r.reported,r.first,r.last,static_cast<unsigned long>(r.tid),r.gen,r.launch,r.serial,r.state);
    r.reported=r.count;++lanes[lane].lines;++lanes[lane].emitted;return true;
}
void rememberRecent(const char* event,U object,U caller,U key,D id,D type,U aux,U header,GStamp stamp,U now) {
    if(!ptr(object)) return;
    auto& r=recentObjects[uIndex(object,uWatchSlots-1)];
    if(r.address!=object) {
        if(r.address) ++recentEvictions;
        r.address=object;r.next=0;r.count=0;
    }
    r.events[r.next]={event,object,caller,key,aux,header,stamp.gen,stamp.launch,now,uSerial,id,type,static_cast<D>(GetCurrentThreadId()),stamp.state};
    r.next=(r.next+1)%recentDepth;if(r.count<recentDepth) ++r.count;
}
void replayRecent(U object,U now) {
    if(!ptr(object)) return;
    auto& r=recentObjects[uIndex(object,uWatchSlots-1)];
    if(r.address!=object) return;
    auto& l=lanes[formLane];rollLane(formLane,now);
    constexpr unsigned replayBudget=128;
    unsigned emit=std::min(r.count,replayBudget-l.replays);
    replayOmitted+=r.count-emit;
    for(unsigned i=emit;i>0;--i) {
        const auto& e=r.events[(r.next+recentDepth-i)%recentDepth];char caller[320]{};location(e.caller,caller,sizeof(caller));
        std::fprintf(output,"UNIFIED_REPLAY tick=%llu epoch=%llu event=%s id=%08lX object=%016llX caller=%s key=%016llX type=%lu aux=%016llX header=%016llX generation=%llu launch=%llu serial=%llu generation_state=%u tid=%lu\n",
            e.tick,epoch.load(),e.event,static_cast<unsigned long>(e.id),e.object,caller,e.key,static_cast<unsigned long>(e.type),e.aux,e.header,e.gen,e.launch,e.serial,e.state,static_cast<unsigned long>(e.tid));
        ++l.replays;++replayRows;
    }
}
U uRecord(const char* event,U object,U caller,U key,D id,D type,U aux,U header,const CONTEXT* seed=nullptr,bool stack=false,GAction action=GAction::sample,U expected=0) {
    if(!active.load(std::memory_order_relaxed)) return 0;
    U ep=epoch.load(std::memory_order_relaxed);++uTotal;
    auto lane=eventLane(event);
    if(!TryAcquireSRWLockExclusive(&lock)) {++uDropped;++laneDrops[lane];return 0;}
    U token=0;
    if(active.load() && ep==epoch.load()) {
        auto stamp=generationStep(object,action,expected);token=stamp.gen;
        if(action==GAction::launch && stamp.state>=3) {
            event="PROJECTILE_SUSPECT_PRIOR_FREE_OR_DTOR";lane=criticalLane;stack=true;
        } else if(!std::strcmp(event,"EFFECT_BEFORE_VCALL") && stamp.state>=3) {
            event="EFFECT_SUSPECT_PRIOR_FREE_OR_DTOR";lane=criticalLane;stack=true;
        }
        auto& l=lanes[lane];++l.seen;
        U now=GetTickCount64();
        rememberRecent(event,object,caller,key,id,type,aux,header,stamp,now);
        auto* r=uFind(event,object,caller,key,id,type,stamp.gen,stamp.launch);
        if(!r) {++uFull;++l.lost;}
        else {
            bool first=!r->count;
            r->last=GetTickCount64();if(first) r->first=r->last;
            ++r->count;r->state=stamp.state;r->serial=++uSerial;r->tid=GetCurrentThreadId();r->aux=aux;r->header=header;
            bool urgent=lane==criticalLane;
            bool rejection=lane==formLane && std::strstr(event,"REJECT");
            rollLane(lane,now);
            if((urgent || (first && (rejection || stack))) && uEmit(*r)) {
                if(stack && l.stacks<stackBudgets[lane]) {++l.stacks;++uStackCount;stackLines(caller,seed);}
                if((rejection && first) || (urgent && first)) replayRecent(object,now);
                std::fflush(output);
            }
        }
    }
    ReleaseSRWLockExclusive(&lock);return token;
}
void unifiedWeaponLocked(const Snapshot& snap,U caller) {
    if(!traceGenerations || snap.status!=Status::found) return;
    for(unsigned i=0;i<2;++i) {
        U object=i?snap.node.address:snap.data;
        if(!ptr(object)) continue;
        uTrack(object);++uTotal;++lanes[weaponLane].seen;
        auto stamp=generationStep(object,GAction::sample);
        const char* name=i?"WEAPON_NODE_GENERATION_SAMPLE":"WEAPON_DATA_GENERATION_SAMPLE";
        auto* r=uFind(name,object,caller,snap.actor,snap.id,snap.slot,stamp.gen,stamp.launch);
        if(!r) {++uFull;++lanes[weaponLane].lost;continue;}
        r->last=GetTickCount64();if(!r->count) r->first=r->last;
        ++r->count;r->serial=++uSerial;r->state=stamp.state;r->tid=GetCurrentThreadId();
        r->aux=i?snap.node.refs:snap.node.address;r->header=i?snap.node.vt:get<U>(object,unknown);
        rememberRecent(name,object,caller,snap.actor,snap.id,snap.slot,r->aux,r->header,stamp,r->last);
    }
}
void unifiedFlush() {
    if(!output) return;
    U now=GetTickCount64();
    for(unsigned i=0;i<uLaneCount;++i) {
        auto lane=static_cast<ULane>(i);auto& l=lanes[i];rollLane(lane,now);
        unsigned scanned=0;
        while(scanned<uLaneSlots && canEmit(lane,now)) {
            auto& r=uRecords[i*uLaneSlots+(l.cursor++%uLaneSlots)];++scanned;
            if(r.event && r.count!=r.reported) uEmit(r);
        }
        U pending=0;
        for(unsigned j=0;j<uLaneSlots;++j) {
            auto& r=uRecords[i*uLaneSlots+j];
            if(r.event) pending+=r.count-r.reported;
        }
        std::fprintf(output,"UNIFIED_LANE tick=%llu epoch=%llu lane=%s seen=%llu contention=%llu table_full=%llu evicted=%llu unreported_evicted=%llu pending=%llu emitted=%llu window_lines=%u budget=%u\n",
            now,epoch.load(),laneNames[i],l.seen,laneDrops[i].load(),l.lost,l.evicted,l.unreported,pending,l.emitted,l.lines,laneBudgets[i]);
    }
    std::fprintf(output,"UNIFIED_COVERAGE tick=%llu epoch=%llu total=%llu dropped=%llu table_full=%llu keys=%llu watch_evictions=%llu stack_samples=%llu ledger_evictions=%llu record_evictions=%llu generation_seq=%llu launch_seq=%llu weapon_capped=%u replay_rows=%llu replay_omitted=%llu recent_evictions=%llu\n",
        now,epoch.load(),uTotal.load(),uDropped.load(),uFull,uRecordsUsed,uWatchEvicted.load(),uStackCount,uLedgerEvicted,uRecordEvicted,uGeneration,uLaunch,unsigned(written>=maxEvents),replayRows,replayOmitted,recentEvictions);
}
void unifiedReset() {
    uRecords.fill(URecord{});uLedger.fill(GRecord{});for(auto& a:uWatch) a.store(0,std::memory_order_relaxed);
    lanes.fill(LaneStats{});for(auto& a:laneDrops) a.store(0,std::memory_order_relaxed);
    for(auto& r:recentObjects) {r.address=0;r.next=0;r.count=0;}
    recentEvictions=0;replayRows=0;replayOmitted=0;
    uTotal=0;uDropped=0;uWatchEvicted=0;uLedgerEvicted=0;uRecordEvicted=0;uFull=0;uStackCount=0;uRecordsUsed=0;
}
U unifiedHeap(const char* event,U a,U caller,U size,U expected) {
    if(!active.load(std::memory_order_relaxed) || (!expected && !uWatched(a))) return 0;
    GAction act=GAction::sample;
    if(!std::strcmp(event,"U_FREE_ENTER")) act=GAction::freeEnter;
    else if(!std::strcmp(event,"U_FREE_RETURN")) {if(!expected) return 0;act=GAction::freeReturn;}
    else if(!std::strcmp(event,"U_ALLOC_ADDRESS_MATCH")) act=GAction::allocate;
    return uRecord(event,a,caller,0,0,0,size,unknown,nullptr,false,act,expected);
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
    if(matched) uTrack(object);else object=0;
    uRecord("FORMID_RELEASE_REQUEST",object,caller,matched?1:0,id,type,c.rcx,vt);
}
void formReject(SafetyHookContext& c) {
    if(traceOwnership) ownershipReject(c);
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
    if(matched) uTrack(object);else object=0;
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
    U vt=get<U>(c.rdi,unknown);bool valid=imageAddress(vt);
    bool detailed=effectDetailed(c.rdi)||!valid;
    if(detailed) uTrack(c.rdi);
    auto x=engineContext(c,imageBase+0xB899E0);
    uRecord(valid?"EFFECT_LIST_REMOVE_PATH":"EFFECT_INVALID_LIST",detailed?c.rdi:0,imageBase+0xB899EA,detailed?actor:0,detailed?id:0,0,detailed?c.rbx:0,vt,&x,!valid);
}
void effectSample(const char* name,U object,U caller,U site,SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !object) return;
    U vt=get<U>(object,unknown);
    bool valid=imageAddress(vt);
    bool invalidDispatch=site==0xB759E5 && valid && !executable(get<U>(vt+0xA8));
    U refs=get<D>(object+8,D(-1));
    U spell=get<U>(object+0x48,unknown),effectItem=get<U>(object+0x50,unknown);
    D spellId=0,mgefId=0;
    U mgef=0;
    if(ptr(spell) && imageAddress(get<U>(spell))) spellId=get<D>(spell+0x14);
    if(valid && ptr(effectItem)) {
        mgef=get<U>(effectItem+0x10,unknown);
        if(ptr(mgef) && get<U>(mgef)==imageBase+0x246C6C0) mgefId=get<D>(mgef+0x14);
    }
    bool detailed=effectDetailed(object)||!valid||invalidDispatch;
    if(detailed) uTrack(object);
    auto x=engineContext(c,imageBase+site);
    if(!valid || invalidDispatch) {
        uRecord(invalidDispatch?"EFFECT_INVALID_DISPATCH":"EFFECT_INVALID_VTABLE",object,caller,site,spellId,0,refs,vt,&x,true,
            site==0xB73B06?GAction::destruct:GAction::sample);
        return;
    }
    if(detailed) {
        uRecord(name,object,caller,effectItem,spellId,0,refs,vt,&x,false,
            site==0xB73B06?GAction::destruct:GAction::sample);
        if(mgefId) uRecord("EFFECT_MGEF",object,caller,mgef,mgefId,0,spellId,effectItem);
        uRecord("EFFECT_METADATA",object,0,spell,spellId,get<std::uint16_t>(object+0x8C,0xffff),get<U>(object+0x58,unknown),get<D>(object+0x84,D(-1)));
    } else {
        uRecord("EFFECT_AGGREGATE",0,caller,site,mgefId,spellId,refs,vt);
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
    if(traceNativeLifetime) nativeCombat(c);
    if(!active.load(std::memory_order_relaxed)) return;
    U value=unknown;bool readable=read(c.rax,value);
    D hdr=D(-1);bool headerOk=readable && (!value || read(value+8,hdr));
    if(headerOk && value && effectDetailed(value)) uTrack(value);
    auto x=engineContext(c,imageBase+0xE690EA);
    uRecord(headerOk?"COMBAT_STRING_SOURCE":"COMBAT_STRING_INVALID",value,imageBase+0xE690F4,c.rbx,0,0,c.rax,hdr,&x,!headerOk);
}
void stringRelease(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !uWatched(c.rdx)) return;
    D hdr=get<D>(c.rdx+8,D(-1));
    uRecord("STRING_RELEASE_HEADER",c.rdx,imageBase+0x167D4E4,0,0,0,c.rsi,hdr);
}
D uFormId(U p) {
    return ptr(p) && imageAddress(get<U>(p))?get<D>(p+0x14):0;
}
bool projectileType(U v) {
    constexpr U types[]{0x257FCF8,0x257EFE8,0x2579E68,0x257DB78,0x257B2F0,0x257D158,0x257BD28,0x257A888};
    for(U t:types) if(v==imageBase+t) return true;
    return false;
}
void projectileCtor(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    uTrack(c.rdi);
    auto x=engineContext(c,imageBase+0xE41857);
    uRecord("PROJECTILE_CTOR_PATH",c.rdi,get<U>(c.rsp+0x28),0,0,0,0,imageBase+0x257FCF8,&x,false,GAction::construct);
}
void projectileCtor2(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    uTrack(c.rsi);
    auto x=engineContext(c,imageBase+0xE41A8A);
    uRecord("PROJECTILE_CTOR_LAUNCHDATA_PATH",c.rsi,get<U>(c.rsp+0x28),0,0,0,0,imageBase+0x257FCF8,&x,false,GAction::construct);
}
void projectileLaunch(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !projectileType(get<U>(c.rbx))) return;
    U a=c.rbx,ld=c.rsi,caller=get<U>(c.rbp+0x5F);
    D id=uFormId(a),base=uFormId(get<U>(ld+0x18)),shooter=uFormId(get<U>(ld+0x20));
    D fresh=get<unsigned char>(c.rbp+0x6F,0xff);
    uTrack(a);
    auto x=engineContext(c,imageBase+0xE424C7);
    uRecord("PROJECTILE_LAUNCH_PATH",a,caller,base,id,fresh,shooter,get<U>(a),&x,true,GAction::launch);
}
void projectileComplete(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !projectileType(get<U>(c.rbx))) return;
    U a=c.rbx,caller=get<U>(c.rbp+0x5F);
    uTrack(a);
    uRecord("PROJECTILE_HANDLE_PUBLISH_PATH",a,caller,0,uFormId(a),0,get<D>(a+0x1A8),get<U>(a));
}
void projectileKill(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !projectileType(get<U>(c.rcx))) return;
    U a=c.rcx;uTrack(a);
    auto x=engineContext(c,imageBase+0xE43740);
    uRecord("PROJECTILE_KILL_REQUEST",a,get<U>(c.rsp),0,uFormId(a),0,get<U>(a+0x260),get<U>(a),&x,true);
}
void projectileDtor(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    U a=c.rcx;uTrack(a);
    auto x=engineContext(c,imageBase+0xE41CAF);
    uRecord("PROJECTILE_BASE_DTOR_PATH",a,get<U>(c.rsp+0x68),0,uFormId(a),0,get<U>(a+0x1A0),get<U>(a),&x,false,GAction::destruct);
}
void effectCtor(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed)) return;
    if(!effectDetailed(c.rbx)) {uRecord("EFFECT_CTOR_AGGREGATE",0,0,0,0,0,0,imageBase+0x25471D0);return;}
    uTrack(c.rbx);
    auto x=engineContext(c,imageBase+0xB7391E);
    uRecord("EFFECT_CTOR_PATH",c.rbx,get<U>(c.rsp+0x48),0,0,0,0,imageBase+0x25471D0,&x,false,GAction::construct);
}
void formAssign(SafetyHookContext& c) {
    if(!active.load(std::memory_order_relaxed) || !uWatched(c.r14)) return;
    uRecord("TRACKED_FORMID_ASSIGN_PATH",c.r14,imageBase+0x31367B,0,static_cast<D>(c.rbp),0,get<D>(c.r14+0x14),get<U>(c.r14));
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
    std::fputs("UNIFIED: independent rolling lane budgets, replay of recent object records at first FormID rejection, routine effects grouped by MGEF/spell/site with address sampling; observations only; generation_state=0 unknown,1 allocation,2 constructor,3 destructor,4 free entry,5 free return; launch serial may change without allocation; late free returns do not change new generation; bounded tables, drops and evictions reported; optional string release covers stock body only.\n",output);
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
            if(traceFormRequests && !traceOwnership)
                uInstall("cetweaks_form_request",target,{0x48,0x89,0x6C,0x24,0x20,0x57,0x48,0x83,0xEC,0x30,0x8B,0xFA},5,uFormEntry,&formRequest);
        } else std::fputs("UNIFIED_HOOK_SKIP cetweaks_form_rejection reason=unknown-chain-or-build\n",output);
    }
    if(traceGenerations)
        uInstall("tracked_formid_assign",imageBase+0x31367B,{0x41,0x89,0x6E,0x14,0x85,0xED,0x74,0x41},6,uIdAssign,&formAssign);
    if(traceProjectiles) {
        uInstall("projectile_ctor",imageBase+0xE41857,{0x48,0x8D,0x05,0x9A,0xE4,0x73,0x01,0x48,0x89,0x07},7,uProjectileCtor,&projectileCtor);
        uInstall("projectile_ctor_launchdata",imageBase+0xE41A8A,{0x48,0x8D,0x05,0x67,0xE2,0x73,0x01,0x48,0x89,0x06},7,uProjectileCtor2,&projectileCtor2);
        uInstall("projectile_launch",imageBase+0xE424C7,{0x48,0x8B,0x8B,0x60,0x02,0,0,0x48,0xBA,0xFF,0xFF,0xFF,0xFF,0xFD,0xFF,0xFF,0xFF},7,uProjectileLaunch,&projectileLaunch);
        uInstall("projectile_publish",imageBase+0xE42B16,{0x48,0x8B,0x75,0x67,0x48,0x8B,0xD3,0x48,0x8B,0xCE},7,uProjectileComplete,&projectileComplete);
        uInstall("projectile_kill",imageBase+0xE43740,{0x40,0x53,0x48,0x83,0xEC,0x20,0x8B,0x81,0x60,0x02,0,0},6,uProjectileKill,&projectileKill);
        uInstall("projectile_dtor",imageBase+0xE41CAF,{0x48,0x8D,0x05,0x42,0xE0,0x73,0x01,0xBA,0xC0,0x09,0,0},7,uProjectileDtor,&projectileDtor);
    }
    if(traceEffects) {
        uInstall("effect_ctor",imageBase+0xB7391E,{0x48,0x8D,0x05,0xAB,0x38,0x9D,0x01,0x49,0x8B,0xF9},7,uEffectCtor,&effectCtor);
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
    auto initial=generationStep(0x123450,GAction::construct);
    auto launch=generationStep(0x123450,GAction::launch);
    auto freed=generationStep(0x123450,GAction::freeEnter);
    auto reused=generationStep(0x123450,GAction::allocate);
    auto late=generationStep(0x123450,GAction::freeReturn,freed.gen);
    auto current=generationStep(0x123450,GAction::sample);
    if(!initial.gen || initial.gen!=launch.gen || !launch.launch || freed.gen!=initial.gen ||
       reused.gen==freed.gen || late.gen!=freed.gen || current.gen!=reused.gen || current.state!=1) return false;
    unifiedReset();
    const char* routine="EFFECT_AGGREGATE";
    for(unsigned i=0;i<uLaneSlots*4;++i) {
        auto* r=uFind(routine,0,0,i,0,0);if(r) {r->count=1;r->last=i;}
    }
    auto* critical=uFind("EFFECT_INVALID_VTABLE",0x123450,0,0,0,0);
    auto* form=uFind("FORMID_DUPLICATE_REJECT",0x123450,0,0,0xff001234,0);
    auto* projectile=uFind("PROJECTILE_LAUNCH_PATH",0x123450,0,0,0,0);
    if(!critical || !form || !projectile || critical==form || form==projectile) return false;
    auto gs=generationStep(0x123450,GAction::construct);
    for(unsigned i=0;i<recentDepth+5;++i) rememberRecent("PROJECTILE_LAUNCH_PATH",0x123450,0,0,0,0,i,0,gs,i);
    auto& history=recentObjects[uIndex(0x123450,uWatchSlots-1)];
    if(history.count!=recentDepth || history.events[(history.next+recentDepth-1)%recentDepth].aux!=recentDepth+4) return false;
    rollLane(effectLane,5000);lanes[effectLane].lines=laneBudgets[effectLane];
    if(canEmit(effectLane,5000)||!canEmit(formLane,5000)||!canEmit(criticalLane,5000)||!canEmit(effectLane,10000)) return false;
    unifiedReset();return !uWatched(0x123450) && !uRecordsUsed;
}
