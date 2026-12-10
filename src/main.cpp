#include <windows.h>
#include <tlhelp32.h>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>

namespace {
using U = std::uint64_t;
using D = std::uint32_t;
constexpr D runtime = 0x010B0F00;
constexpr U lookupRead = 0xC82BB8;
constexpr U controlMask = 0xFFFF00FF;
constexpr unsigned maxThreads = 512;
constexpr unsigned queueSize = 4096;
constexpr unsigned maxFrames = 18;
constexpr U unknown = ~U{0};

struct Interface {
    D f4seVersion, runtimeVersion, editorVersion, isEditor;
    void* (*query)(D);
    D (*handle)();
    D (*releaseIndex)();
};
struct Message {
    const char* sender;
    D type, dataLen;
    void* data;
};
struct Messaging {
    D version;
    bool (*listen)(D, const char*, void(*)(Message*));
};
struct VersionData {
    D dataVersion, pluginVersion;
    char name[256], author[256];
    D addressIndependence, structureIndependence, compatibleVersions[16];
    D seVersionRequired, reservedNonBreaking, reservedBreaking;
    unsigned char reserved[512];
};

enum class Kind : D {
    start, reset, discover, cacheWrite, vtableWrite, refWrite, bipedWrite,
    sampleCache, sampleNode, sampleBiped, sampleSlot, rawWrite, stopped, geometryWrite, sampleGeometry
};
const char* kindName(Kind k) {
    switch (k) {
    case Kind::start: return "START";
    case Kind::reset: return "RESET";
    case Kind::discover: return "DISCOVER";
    case Kind::cacheWrite: return "CACHE_WRITE";
    case Kind::vtableWrite: return "NODE_VTABLE_WRITE";
    case Kind::refWrite: return "NODE_REFCOUNT_WRITE";
    case Kind::bipedWrite: return "BIPED_WRITE";
    case Kind::geometryWrite: return "WEAPON_PART_WRITE";
    case Kind::sampleGeometry: return "SAMPLE_WEAPON_PART";
    case Kind::sampleCache: return "SAMPLE_CACHE";
    case Kind::sampleNode: return "SAMPLE_NODE";
    case Kind::sampleBiped: return "SAMPLE_BIPED";
    case Kind::sampleSlot: return "SAMPLE_SLOT";
    case Kind::rawWrite: return "UNMATCHED_WATCH_WRITE";
    case Kind::stopped: return "LIMIT_REACHED";
    }
    return "UNKNOWN";
}

struct Plan {
    std::array<U, 4> a{};
    U control{};
    void add(unsigned i, U address, unsigned mode) {
        if (!address) return;
        a[i] = address;
        control |= (U{1} << (2 * i)) | (U{mode} << (16 + 4 * i));
    }
    bool operator==(const Plan&) const = default;
};
struct Thread {
    std::atomic<D> tid{};
    std::atomic<U> revision{};
    HANDLE handle{};
    Plan plan{};
};
struct State {
    bool enabled{};
    U revision{1}, actor{}, cache{}, node{}, cacheValue{}, nodeVt{}, refs{}, biped{}, partField{}, partValue{};
};
struct Event {
    Kind kind{};
    D tid{}, nframes{}, ok{};
    U tick{}, epoch{}, actor{}, cache{}, node{}, address{}, before{unknown}, after{unknown}, rip{};
    U cacheValue{}, nodeVt{}, refs{}, biped{}, partField{}, partValue{};
    U regs[8]{};
    U frames[maxFrames]{};
};

U imageBase{};
D actorID = 0x4800D157;
D weaponID = 0x0302C8B0;
D pollMs = 250, verifyMs = 3000, maxEvents = 50000;
bool watchRefs = true, watchPart = true;
FILE* output{};
PVOID veh{};
HANDLE worker{};
std::atomic<bool> stop{}, limitHit{};
std::atomic<U> dropped{}, handled{}, epoch{1};
SRWLOCK stateLock = SRWLOCK_INIT, queueLock = SRWLOCK_INIT;
State state{};
std::array<Thread, maxThreads> threads{};
std::array<Event, queueSize> ring{};
unsigned head{}, tail{};

bool pointer(U p, unsigned alignment = 8) {
    return p >= 0x10000 && p < 0x0000800000000000ULL && !(p & (alignment - 1));
}
template<class T> bool read(U p, T& value) {
    SIZE_T n{};
    return p && ReadProcessMemory(GetCurrentProcess(), reinterpret_cast<LPCVOID>(p), &value, sizeof(value), &n)
        && n == sizeof(value);
}
template<class T> T get(U p) {
    T v{};
    read(p, v);
    return v;
}
U valueAt(U a, unsigned i, bool& ok) {
    if (i == 3) {
        D v{};
        ok = read(a, v);
        return ok ? U(v) : unknown;
    }
    U v{};
    ok = read(a, v);
    return ok ? v : unknown;
}

void capture(Event& e, const CONTEXT* original) {
    if (!original) return;
    e.rip = original->Rip;
    e.regs[0] = original->Rax;
    e.regs[1] = original->Rbx;
    e.regs[2] = original->Rcx;
    e.regs[3] = original->Rdx;
    e.regs[4] = original->Rsi;
    e.regs[5] = original->Rdi;
    e.regs[6] = original->R8;
    e.regs[7] = original->R9;
    CONTEXT c = *original;
    __try {
        for (unsigned i = 0; i < maxFrames && pointer(c.Rip, 1) && pointer(c.Rsp); ++i) {
            e.frames[e.nframes++] = c.Rip;
            DWORD64 base{};
            auto fn = RtlLookupFunctionEntry(c.Rip, &base, nullptr);
            U oldSp = c.Rsp;
            if (fn) {
                PVOID handlerData{};
                DWORD64 frame{};
                RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, c.Rip, fn, &c, &handlerData, &frame, nullptr);
            } else {
                c.Rip = get<U>(c.Rsp);
                c.Rsp += 8;
            }
            if (c.Rsp <= oldSp) break;
        }
    } __except(EXCEPTION_EXECUTE_HANDLER) {}
}
Event makeEvent(Kind k, U address, U before, U after, bool ok, const State& s) {
    Event e{};
    e.kind = k;
    e.tick = GetTickCount64();
    e.tid = GetCurrentThreadId();
    e.epoch = epoch.load(std::memory_order_relaxed);
    e.actor = s.actor;
    e.cache = s.cache;
    e.node = s.node;
    e.cacheValue = s.cacheValue;
    e.nodeVt = s.nodeVt;
    e.refs = s.refs;
    e.biped = s.biped;
    e.partField = s.partField;
    e.partValue = s.partValue;
    e.address = address;
    e.before = before;
    e.after = after;
    e.ok = ok ? 1u : 0u;
    return e;
}
void enqueue(const Event& e) {
    if (!TryAcquireSRWLockExclusive(&queueLock)) {
        ++dropped;
        return;
    }
    unsigned next = (head + 1) % queueSize;
    if (next == tail) ++dropped;
    else { ring[head] = e; head = next; }
    ReleaseSRWLockExclusive(&queueLock);
}
bool dequeue(Event& e) {
    AcquireSRWLockExclusive(&queueLock);
    bool found = tail != head;
    if (found) { e = ring[tail]; tail = (tail + 1) % queueSize; }
    ReleaseSRWLockExclusive(&queueLock);
    return found;
}
Plan desired(const State& s) {
    Plan p{};
    if (!s.enabled || limitHit.load(std::memory_order_relaxed)) return p;
    if (pointer(s.actor) && pointer(s.cache)) p.add(0, watchPart && pointer(s.partField) ? s.partField : s.actor + 0x428, 9);
    else if (imageBase) p.add(0, imageBase + lookupRead, 0);
    if (pointer(s.cache)) p.add(1, s.cache, 9);
    if (pointer(s.node)) {
        p.add(2, s.node, 9);
        if (watchRefs) p.add(3, s.node + 8, 13);
    }
    return p;
}
void observeNode(State& s, U p) {
    if (pointer(p) && p != s.node) {
        s.node = p;
        s.nodeVt = get<U>(p);
        s.refs = get<D>(p + 8);
    }
}
void setCache(State& s, U a, U v) {
    s.cache = a;
    s.cacheValue = v;
    observeNode(s, v);
}
U slotMask(unsigned i) { return (U{3} << (2 * i)) | (U{15} << (16 + 4 * i)); }
U dr(const CONTEXT& c, unsigned i) {
    switch (i) {
    case 0: return c.Dr0;
    case 1: return c.Dr1;
    case 2: return c.Dr2;
    default: return c.Dr3;
    }
}
void setDr(CONTEXT& c, unsigned i, U a) {
    switch (i) {
    case 0: c.Dr0 = a; break;
    case 1: c.Dr1 = a; break;
    case 2: c.Dr2 = a; break;
    default: c.Dr3 = a; break;
    }
}
bool owns(const CONTEXT& c, const Plan& p, unsigned i) {
    return p.a[i] && (c.Dr7 & slotMask(i)) == (p.control & slotMask(i)) && dr(c, i) == p.a[i];
}
bool hasForeign(const CONTEXT& c, const Plan& p) {
    if (c.Dr7 & 0x2000) return true;
    for (unsigned i = 0; i < 4; ++i)
        if ((c.Dr7 & (U{3} << (2*i))) && !owns(c, p, i)) return true;
    return false;
}
void apply(CONTEXT& c, const Plan& p) {
    for (unsigned i = 0; i < 4; ++i) setDr(c, i, p.a[i]);
    c.Dr7 = (c.Dr7 & ~controlMask) | p.control;
    c.Dr6 &= ~U{15};
    c.ContextFlags |= CONTEXT_DEBUG_REGISTERS;
}
void releaseOwned(CONTEXT& c, const Plan& p) {
    for (unsigned i = 0; i < 4; ++i) {
        if (!owns(c, p, i)) continue;
        c.Dr7 &= ~slotMask(i);
        setDr(c, i, 0);
        c.Dr6 &= ~(U{1} << i);
    }
    c.ContextFlags |= CONTEXT_DEBUG_REGISTERS;
}
Thread* findThread(D tid) {
    for (auto& t : threads) if (t.tid.load(std::memory_order_acquire) == tid) return &t;
    return nullptr;
}
bool matchingActor(U p) {
    return pointer(p) && get<D>(p + 0x14) == actorID;
}
bool matchingWeapon(U p) {
    return pointer(p) && get<unsigned char>(p + 0x1A) == 0x2B &&
        (!weaponID || get<D>(p + 0x14) == weaponID);
}
bool findPart(U actor, U& field, U& value) {
    U biped{};
    if (!matchingActor(actor) || !read(actor+0x428,biped) || !pointer(biped)) return false;
    U candidate{}, model{}, form{}, part{};
    for (unsigned i=0;i<44;++i) {
        U entry=biped+0x10+U(i)*0x58;
        U f{}, p{};
        if (!read(entry,f) || !read(entry+0x30,p)) return false;
        if (matchingWeapon(f)) {
            if (candidate) return false;
            candidate=entry+0x30; model=p; form=f; part=entry;
        }
    }
    if (!candidate || get<U>(actor+0x428)!=biped || get<U>(part)!=form ||
        get<U>(candidate)!=model || !matchingActor(actor)) return false;
    field=candidate;
    value=model;
    return true;
}
void refreshPart(State& st) {
    U f{}, v{};
    if (!watchPart || !findPart(st.actor,f,v)) {
        if (st.partField) enqueue(makeEvent(Kind::sampleGeometry,st.partField,st.partValue,unknown,false,st));
        st.partField=st.partValue=0;
        return;
    }
    if (st.partField!=f || st.partValue!=v) {
        U prev=st.partField==f ? st.partValue : unknown;
        st.partField=f;
        st.partValue=v;
        enqueue(makeEvent(Kind::sampleGeometry,f,prev,v,true,st));
    }
}
LONG CALLBACK exception(EXCEPTION_POINTERS* ep) {
    if (!ep || !ep->ExceptionRecord || !ep->ContextRecord ||
        ep->ExceptionRecord->ExceptionCode != EXCEPTION_SINGLE_STEP) return EXCEPTION_CONTINUE_SEARCH;
    auto* t = findThread(GetCurrentThreadId());
    if (!t) return EXCEPTION_CONTINUE_SEARCH;
    auto& c = *ep->ContextRecord;
    Plan oldPlan = t->plan;
    U hits = c.Dr6 & 15, ours{};
    for (unsigned i = 0; i < 4; ++i)
        if ((hits & (U{1} << i)) && owns(c, oldPlan, i)) ours |= U{1} << i;
    if (!ours) return EXCEPTION_CONTINUE_SEARCH;
    bool execution = (ours & 1) && oldPlan.a[0] == imageBase + lookupRead && imageBase;
    c.Dr6 &= ~ours;
    if (execution) c.EFlags |= 0x10000;
    ++handled;
    Event events[4]{};
    unsigned n{};
    bool foreign = hasForeign(c, oldPlan);
    if (TryAcquireSRWLockExclusive(&stateLock)) {
        Plan prior = desired(state);
        if (state.enabled && !limitHit.load(std::memory_order_relaxed)) {
            if (execution && matchingActor(c.Rsi) &&
                matchingWeapon(get<U>(c.Rsp + 0x20)) && pointer(c.Rax)) {
                if (state.actor != c.Rsi) {
                    state.actor = c.Rsi;
                    state.node = state.nodeVt = state.refs = state.partField = state.partValue = 0;
                    state.biped = get<U>(state.actor + 0x428);
                }
                U a = c.Rax + 0x30;
                U v{};
                if (read(a, v)) {
                    U prev = state.cacheValue;
                    setCache(state, a, v);
                    refreshPart(state);
                    events[n++] = makeEvent(Kind::discover, a, prev, v, true, state);
                }
            }
            for (unsigned i = 0; i < 4 && n < 4; ++i) {
                if (!(ours & (U{1} << i)) || (i == 0 && execution)) continue;
                U a = oldPlan.a[i];
                bool ok{};
                U v = valueAt(a, i, ok);
                U prev = unknown;
                Kind kind = Kind::rawWrite;
                if (i == 0 && a == state.actor + 0x428) {
                    kind = Kind::bipedWrite; prev = state.biped;
                    if (ok) state.biped = v;
                } else if (i == 0 && a == state.partField) {
                    kind = Kind::geometryWrite; prev = state.partValue;
                    if (ok) state.partValue = v;
                } else if (i == 1 && a == state.cache) {
                    kind = Kind::cacheWrite; prev = state.cacheValue;
                    if (ok) setCache(state, a, v);
                } else if (i == 2 && a == state.node) {
                    kind = Kind::vtableWrite; prev = state.nodeVt;
                    if (ok) state.nodeVt = v;
                } else if (i == 3 && a == state.node + 8) {
                    kind = Kind::refWrite; prev = state.refs;
                    if (ok) state.refs = v;
                }
                events[n++] = makeEvent(kind, a, prev, v, ok, state);
            }
        }
        Plan next = desired(state);
        if (!(prior == next)) ++state.revision;
        if (!foreign) {
            apply(c, next);
            t->plan = next;
            t->revision.store(state.revision, std::memory_order_release);
        }
        ReleaseSRWLockExclusive(&stateLock);
    } else {
        ++dropped;
        State empty{};
        empty.cache=oldPlan.a[1]; empty.node=oldPlan.a[2];
        for (unsigned i = 0; i < 4; ++i) {
            if (!(ours & (U{1} << i)) || (i == 0 && execution)) continue;
            bool ok{};
            U v = valueAt(oldPlan.a[i], i, ok);
            events[n++] = makeEvent(Kind::rawWrite, oldPlan.a[i], unknown, v, ok, empty);
        }
    }
    for (unsigned i = 0; i < n; ++i) {
        capture(events[i], &c);
        enqueue(events[i]);
    }
    if ((hits & ~ours) || (c.Dr6 & 0xE000)) return EXCEPTION_CONTINUE_SEARCH;
    return EXCEPTION_CONTINUE_EXECUTION;
}

enum class Scan : unsigned { unavailable, absent, found };
Scan scan(U actor, U& a, U& v) {
    if (!matchingActor(actor)) return Scan::unavailable;
    U process{}, middle{}, array{};
    D count{};
    if (!read(actor + 0x300, process) || !pointer(process) ||
        !read(process + 8, middle) || !pointer(middle) ||
        !read(middle + 0x288, array) || !read(middle + 0x298, count) || count > 64)
        return Scan::unavailable;
    if (count && !pointer(array)) return Scan::unavailable;
    U item{}, data{}, entry{};
    for (D i = 0; i < count; ++i) {
        U at = array + U(i)*0x28;
        U f{}, d{};
        if (!read(at, f) || !read(at+0x20, d)) return Scan::unavailable;
        if (matchingWeapon(f) && pointer(d)) {
            if (entry) return Scan::unavailable;
            entry = at; item = f; data = d;
        }
    }
    if (get<U>(actor+0x300) != process || get<U>(process+8) != middle ||
        get<U>(middle+0x288) != array || get<D>(middle+0x298) != count || !matchingActor(actor))
        return Scan::unavailable;
    if (!entry) return Scan::absent;
    a = data + 0x30;
    if (!read(a, v) || get<U>(entry) != item || get<U>(entry+0x20) != data)
        return Scan::unavailable;
    return Scan::found;
}
void sample() {
    AcquireSRWLockExclusive(&stateLock);
    Plan prior = desired(state);
    if (state.enabled && state.actor && !limitHit.load(std::memory_order_relaxed)) {
        if (!matchingActor(state.actor)) {
            enqueue(makeEvent(Kind::sampleSlot, state.cache, state.cache, 0, false, state));
            state.actor = state.cache = state.cacheValue = state.node = state.nodeVt = state.refs = state.biped = state.partField = state.partValue = 0;
        } else {
            U a{}, v{}, b{};
            Scan result = scan(state.actor, a, v);
            if (result == Scan::found) {
                if (a != state.cache) {
                    enqueue(makeEvent(Kind::sampleSlot, a, state.cache, a, true, state));
                    setCache(state, a, v);
                } else if (v != state.cacheValue) {
                    enqueue(makeEvent(Kind::sampleCache, a, state.cacheValue, v, true, state));
                    setCache(state, a, v);
                }
            } else if (result == Scan::absent && state.cache) {
                enqueue(makeEvent(Kind::sampleSlot, state.cache, state.cache, 0, true, state));
                state.cache = state.cacheValue = 0;
            }
            if (read(state.actor+0x428, b) && b != state.biped) {
                enqueue(makeEvent(Kind::sampleBiped, state.actor+0x428, state.biped, b, true, state));
                state.biped = b;
            }
            refreshPart(state);
            if (state.node) {
                U vt{};
                D ref{};
                if (read(state.node, vt) && vt != state.nodeVt) {
                    enqueue(makeEvent(Kind::sampleNode, state.node, state.nodeVt, vt, true, state));
                    state.nodeVt = vt;
                }
                if (read(state.node+8, ref) && U(ref) != state.refs) {
                    enqueue(makeEvent(Kind::sampleNode, state.node+8, state.refs, ref, true, state));
                    state.refs = ref;
                }
            }
        }
    }
    if (!(prior == desired(state))) ++state.revision;
    ReleaseSRWLockExclusive(&stateLock);
}
struct Coverage { unsigned total{}, armed{}, foreign{}, failed{}, pending{}; };
bool configure(Thread& t, const Plan& next, U revision, bool verify, Coverage& cov) {
    if (!verify && t.revision.load(std::memory_order_acquire) == revision) {
        ++cov.armed;
        return true;
    }
    DWORD previous = SuspendThread(t.handle);
    if (previous == DWORD(-1)) { ++cov.failed; return false; }
    if (previous != 0) { ResumeThread(t.handle); ++cov.pending; return false; }
    if (t.revision.load(std::memory_order_acquire)>revision) { ResumeThread(t.handle); ++cov.armed; return true; }
    alignas(16) CONTEXT c{};
    c.ContextFlags = CONTEXT_DEBUG_REGISTERS;
    bool success = false, foreign = false;
    if (GetThreadContext(t.handle, &c)) {
        foreign = hasForeign(c, t.plan);
        if (foreign) {
            releaseOwned(c, t.plan);
            success = SetThreadContext(t.handle, &c) != FALSE;
            if (success) { t.plan = {}; t.revision.store(0, std::memory_order_release); }
        } else {
            apply(c, next);
            success = SetThreadContext(t.handle, &c) != FALSE;
            if (success) { t.plan = next; t.revision.store(revision, std::memory_order_release); }
        }
    }
    ResumeThread(t.handle);
    if (foreign) ++cov.foreign;
    else if (success) ++cov.armed;
    if (!success) ++cov.failed;
    return success && !foreign;
}
void reap() {
    for (auto& t : threads) {
        if (t.handle && WaitForSingleObject(t.handle, 0) == WAIT_OBJECT_0) {
            t.tid.store(0, std::memory_order_release);
            CloseHandle(t.handle);
            t.handle = nullptr;
            t.plan = {};
            t.revision.store(0, std::memory_order_relaxed);
        }
    }
}
Coverage updateThreads(bool verify) {
    Coverage cov{};
    Plan p;
    U revision;
    AcquireSRWLockShared(&stateLock);
    p = desired(state);
    revision = state.revision;
    ReleaseSRWLockShared(&stateLock);
    reap();
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0);
    if (snap == INVALID_HANDLE_VALUE) { ++cov.failed; return cov; }
    THREADENTRY32 te{};
    te.dwSize = sizeof(te);
    if (Thread32First(snap, &te)) do {
        if (te.th32OwnerProcessID != GetCurrentProcessId() || te.th32ThreadID == GetCurrentThreadId()) continue;
        ++cov.total;
        auto* t = findThread(te.th32ThreadID);
        if (!t) {
            if (!p.control) continue;
            for (auto& f : threads) if (!f.handle) { t = &f; break; }
            if (!t) { ++cov.failed; continue; }
            t->handle = OpenThread(THREAD_SUSPEND_RESUME|THREAD_GET_CONTEXT|THREAD_SET_CONTEXT|SYNCHRONIZE,
                FALSE, te.th32ThreadID);
            if (!t->handle) { ++cov.failed; continue; }
            t->plan = {};
            t->revision.store(0, std::memory_order_relaxed);
            t->tid.store(te.th32ThreadID, std::memory_order_release);
        }
        configure(*t, p, revision, verify, cov);
    } while (Thread32Next(snap, &te));
    CloseHandle(snap);
    return cov;
}
void addressText(U a, char* out, size_t cap) {
    MEMORY_BASIC_INFORMATION mbi{};
    if (a && VirtualQuery(reinterpret_cast<LPCVOID>(a), &mbi, sizeof(mbi)) && mbi.Type == MEM_IMAGE) {
        char path[MAX_PATH]{};
        if (GetModuleFileNameA(static_cast<HMODULE>(mbi.AllocationBase), path, MAX_PATH)) {
            const char* name = std::strrchr(path, '\\');
            std::snprintf(out, cap, "%s+%llX", name ? name+1 : path,
                static_cast<unsigned long long>(a-reinterpret_cast<U>(mbi.AllocationBase)));
            return;
        }
    }
    std::snprintf(out, cap, "0x%llX", static_cast<unsigned long long>(a));
}
void typeText(U vt, char* out, size_t cap) {
    out[0] = 0;
    MEMORY_BASIC_INFORMATION mbi{};
    if (!pointer(vt) || !VirtualQuery(reinterpret_cast<LPCVOID>(vt), &mbi, sizeof(mbi)) || mbi.Type != MEM_IMAGE) return;
    U col = get<U>(vt-8);
    D signature{}, type{};
    if (!pointer(col) || !read(col, signature) || signature != 1 || !read(col+12, type)) return;
    U base = reinterpret_cast<U>(mbi.AllocationBase);
    for (size_t i = 0; i+1 < cap; ++i) {
        char ch{};
        if (!read(base+type+16+i, ch) || !ch) { out[i] = 0; return; }
        if (ch < 32 || ch > 126) { out[0] = 0; return; }
        out[i] = ch;
    }
    out[cap-1] = 0;
}
void writeEvent(const Event& e) {
    char where[320]{}, cls[128]{};
    addressText(e.rip, where, sizeof(where));
    if (e.kind == Kind::vtableWrite || (e.kind == Kind::sampleNode && e.address == e.node))
        typeText(e.after, cls, sizeof(cls));
    else if (e.nodeVt) typeText(e.nodeVt,cls,sizeof(cls));
    std::fprintf(output,
        "%llu epoch=%llu tid=%lu %s actor=%016llX slot=%016llX node=%016llX address=%016llX before=%016llX after=%016llX read=%lu ip=%s type=%s\n",
        e.tick, e.epoch, static_cast<unsigned long>(e.tid), kindName(e.kind), e.actor, e.cache,
        e.node, e.address, e.before, e.after, static_cast<unsigned long>(e.ok), where, cls);
    std::fprintf(output,"  snapshot cacheValue=%016llX nodeVtable=%016llX refs=%llu biped=%016llX partField=%016llX partValue=%016llX%s\n", e.cacheValue,e.nodeVt,e.refs,e.biped,e.partField,e.partValue,
        e.kind==Kind::refWrite && e.ok && e.after==0 && e.node && e.cacheValue==e.node ? " ZERO_COUNT_CACHE_MATCH" : "");
    if (e.rip) {
        std::fprintf(output,"  registers rax=%016llX rbx=%016llX rcx=%016llX rdx=%016llX rsi=%016llX rdi=%016llX r8=%016llX r9=%016llX\n",
            e.regs[0],e.regs[1],e.regs[2],e.regs[3],e.regs[4],e.regs[5],e.regs[6],e.regs[7]);
        unsigned char bytes[16]{};
        SIZE_T n{};
        if (e.rip >= 16 && ReadProcessMemory(GetCurrentProcess(), reinterpret_cast<LPCVOID>(e.rip-16),bytes,sizeof(bytes),&n) && n==sizeof(bytes)) {
            std::fputs("  preceding16=", output);
            for (auto b:bytes) std::fprintf(output,"%02X", static_cast<unsigned>(b));
            std::fputc('\n',output);
        }
        for (D i=0;i<e.nframes;++i) {
            addressText(e.frames[i],where,sizeof(where));
            std::fprintf(output,"  #%02lu %s\n",static_cast<unsigned long>(i),where);
        }
    }
}
DWORD WINAPI run(void*) {
    U lastVerify{}, lastReport{}, written{};
    while (!stop.load(std::memory_order_acquire)) {
        U now = GetTickCount64();
        sample();
        bool verify = now-lastVerify >= verifyMs;
        auto cov = updateThreads(verify);
        if (verify) lastVerify = now;
        Event e{};
        while (dequeue(e)) {
            if (written < maxEvents) { writeEvent(e); ++written; }
            else if (!limitHit.exchange(true)) {
                std::fputs("LIMIT_REACHED watchpoints will be removed\n", output);
                AcquireSRWLockExclusive(&stateLock);
                ++state.revision;
                ReleaseSRWLockExclusive(&stateLock);
            }
        }
        if (now-lastReport >= 5000) {
            std::fprintf(output,"COVERAGE tick=%llu threads=%u armed_or_current=%u foreign=%u failed=%u pending=%u traps=%llu drops=%llu events=%llu\n",
                now,cov.total,cov.armed,cov.foreign,cov.failed,cov.pending,handled.load(),dropped.load(),written);
            lastReport=now;
        }
        std::fflush(output);
        Sleep(pollMs);
    }
    AcquireSRWLockExclusive(&stateLock);
    state.enabled=false;
    ++state.revision;
    ReleaseSRWLockExclusive(&stateLock);
    updateThreads(true);
    return 0;
}
void reset(bool enabled, D reason) {
    AcquireSRWLockExclusive(&stateLock);
    U revision = state.revision+1;
    state = {};
    state.enabled = enabled;
    state.revision = revision;
    ++epoch;
    auto e=makeEvent(Kind::reset,reason,0,enabled?1:0,true,state);
    ReleaseSRWLockExclusive(&stateLock);
    enqueue(e);
}
void onMessage(Message* m) {
    if (!m) return;
    if (m->type==2) reset(false,m->type);
    else if (m->type==3) reset(m->data!=nullptr,m->type);
    else if (m->type==8) reset(true,m->type);
}
D config(const char* name, D fallback) {
    char def[32]{}, value[64]{};
    std::snprintf(def,sizeof(def),"0x%lX",static_cast<unsigned long>(fallback));
    GetPrivateProfileStringA("Trace",name,def,value,sizeof(value),".\\Data\\F4SE\\Plugins\\WeaponNodeTrace.ini");
    char* end{};
    unsigned long result=std::strtoul(value,&end,0);
    return end!=value && *end==0 ? static_cast<D>(result) : fallback;
}
bool validSite() {
    constexpr unsigned char expected[]{0x48,0x8B,0x78,0x30,0x48,0x85,0xFF,0x75,0x5B};
    std::array<unsigned char,sizeof(expected)> bytes{};
    return read(imageBase+lookupRead,bytes) && std::memcmp(bytes.data(),expected,sizeof(expected))==0;
}
}

extern "C" {
__declspec(dllexport) extern const VersionData F4SEPlugin_Version = {
    1, 2, "WeaponNodeTrace", "", 0, 0, {runtime}, 0, 0, 0, {}
};
__declspec(dllexport) bool F4SEPlugin_Load(const Interface* f4se) {
    if (!f4se || f4se->isEditor || f4se->runtimeVersion != runtime) return false;
    imageBase = reinterpret_cast<U>(GetModuleHandleW(nullptr));
    actorID=config("ActorFormID",actorID);
    weaponID=config("WeaponFormID",weaponID);
    pollMs=std::clamp(config("PollMs",pollMs),100u,2000u);
    verifyMs=std::clamp(config("VerifyMs",verifyMs),1000u,10000u);
    maxEvents=std::clamp(config("MaxEvents",maxEvents),1000u,200000u);
    watchRefs=config("WatchReferenceCounts",1)!=0;
    watchPart=config("WatchWeaponPart",1)!=0;
    if (!actorID || !imageBase) return false;
    if (fopen_s(&output,"Data\\F4SE\\Plugins\\WeaponNodeTrace.log","a") || !output) return false;
    SYSTEMTIME st{};
    GetLocalTime(&st);
    std::fprintf(output,"\nSESSION %04u-%02u-%02u %02u:%02u:%02u runtime=%08lX actor=%08lX weapon=%08lX base=%016llX\n",
        unsigned(st.wYear),unsigned(st.wMonth),unsigned(st.wDay),unsigned(st.wHour),unsigned(st.wMinute),unsigned(st.wSecond),
        static_cast<unsigned long>(runtime),static_cast<unsigned long>(actorID),static_cast<unsigned long>(weaponID),imageBase);
    if (!validSite()) {
        std::fputs("DISABLED unexpected lookup instruction\n",output);
        std::fclose(output); output=nullptr; return false;
    }
    auto* messaging=static_cast<Messaging*>(f4se->query(1));
    if (!messaging || !messaging->version) { std::fclose(output); output=nullptr; return false; }
    std::fputs("WATCH data-trap IP is after instruction; samples have no writer; before/after reads can race; coverage is incomplete between refreshes\n",output);
    std::fflush(output);
    veh=AddVectoredExceptionHandler(1,exception);
    if (!veh) { std::fclose(output); output=nullptr; return false; }
    worker=CreateThread(nullptr,0,run,nullptr,0,nullptr);
    if (!worker) {
        RemoveVectoredExceptionHandler(veh); std::fclose(output); output=nullptr; return false;
    }
    if (!messaging->listen(f4se->handle(),"F4SE",onMessage)) {
        stop.store(true);
        WaitForSingleObject(worker,INFINITE);
        CloseHandle(worker);
        RemoveVectoredExceptionHandler(veh);
        std::fclose(output); output=nullptr; return false;
    }
    CloseHandle(worker);
    return true;
}
}

#ifdef TRACE_SELFTEST
namespace {
alignas(8) U testSlot{};
alignas(8) U testObject[2]{};
DWORD WINAPI testWriter(void*) {
    *reinterpret_cast<volatile U*>(&testSlot)=reinterpret_cast<U>(testObject);
    *reinterpret_cast<volatile U*>(&testObject[1])=7;
    *reinterpret_cast<volatile U*>(&testObject[0])=0x12345678;
    *reinterpret_cast<volatile U*>(&testSlot)=0;
    return 0;
}
}
int main() {
    state.enabled=true;
    state.cache=reinterpret_cast<U>(&testSlot);
    auto p=desired(state);
    if (p.a[1]!=state.cache || ((p.control>>20)&15)!=9) return 1;
    auto handler=AddVectoredExceptionHandler(1,exception);
    if (!handler) return 2;
    DWORD tid{};
    HANDLE h=CreateThread(nullptr,0,testWriter,nullptr,CREATE_SUSPENDED,&tid);
    if (!h) return 3;
    auto& t=threads[0];
    t.handle=h;
    t.tid.store(tid);
    alignas(16) CONTEXT c{};
    c.ContextFlags=CONTEXT_DEBUG_REGISTERS;
    if (!GetThreadContext(h,&c) || hasForeign(c,{})) return 4;
    apply(c,p);
    t.plan=p;
    if (!SetThreadContext(h,&c)) return 5;
    if (ResumeThread(h)==DWORD(-1) || WaitForSingleObject(h,5000)!=WAIT_OBJECT_0) return 6;
    CloseHandle(h);
    RemoveVectoredExceptionHandler(handler);
    unsigned cacheWrites{}, refs{}, vt{};
    Event e{};
    while (dequeue(e)) {
        if(e.kind==Kind::cacheWrite) ++cacheWrites;
        if(e.kind==Kind::refWrite && e.after==7) ++refs;
        if(e.kind==Kind::vtableWrite && e.after==0x12345678) ++vt;
    }
    if(cacheWrites!=2 || refs!=1 || vt!=1 || testSlot!=0 || testObject[1]!=7) return 7;
    return 0;
}
#endif
