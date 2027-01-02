#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <queue>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct ClauseData {
    std::vector<int> lits;
    bool isTaut = false;
    bool alive = true;
};

struct RawStep {
    bool isDel = false;
    int64_t id = 0;
    std::vector<int> lits;
    std::vector<int64_t> hints;
    std::vector<int64_t> delIds;
    std::vector<int64_t> usedDeps;
    bool isRat = false;
    bool isTaut = false;
};

static inline size_t litIndex(int lit) {
    return lit > 0 ? static_cast<size_t>(2 * lit) : static_cast<size_t>(2 * (-lit) + 1);
}

static void canonicalizeLits(const std::vector<int> &raw, std::vector<int> &out, bool &isTaut) {
    out = raw;
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    isTaut = false;
    for (int a : out) {
        if (std::binary_search(out.begin(), out.end(), -a)) {
            isTaut = true;
            break;
        }
    }
}

static bool readCnf(const std::string &path, int &numVars, int64_t &numClauses,
                    std::vector<ClauseData> &origClauses) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Cannot open CNF: " << path << "\n";
        return false;
    }
    numVars = 0;
    numClauses = 0;
    origClauses.clear();
    origClauses.push_back(ClauseData{});
    bool seenHeader = false;
    std::string line;
    std::vector<int> cur;
    while (std::getline(in, line)) {
        size_t first = line.find_first_not_of(" \t\r\n");
        if (first == std::string::npos || line[first] == 'c') continue;
        std::istringstream iss(line);
        if (line[first] == 'p') {
            std::string p, fmt;
            iss >> p >> fmt >> numVars >> numClauses;
            if (fmt != "cnf") {
                std::cerr << "Unsupported DIMACS format: " << fmt << "\n";
                return false;
            }
            seenHeader = true;
            continue;
        }
        int lit = 0;
        while (iss >> lit) {
            if (lit == 0) {
                ClauseData cd;
                canonicalizeLits(cur, cd.lits, cd.isTaut);
                origClauses.push_back(std::move(cd));
                cur.clear();
            } else {
                cur.push_back(lit);
            }
        }
    }
    if (!seenHeader || !cur.empty()) {
        std::cerr << "Malformed CNF header or trailing literals: " << path << "\n";
        return false;
    }
    if (static_cast<int64_t>(origClauses.size() - 1) != numClauses) {
        std::cerr << "Clause count mismatch in CNF: expected " << numClauses
                  << " got " << (origClauses.size() - 1) << "\n";
        return false;
    }
    return true;
}

static bool readLrat(const std::string &path, std::vector<RawStep> &steps) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Cannot open LRAT: " << path << "\n";
        return false;
    }
    steps.clear();
    int64_t id = 0;
    while (in >> id) {
        std::string tok;
        if (!(in >> tok)) {
            std::cerr << "Truncated LRAT step id=" << id << "\n";
            return false;
        }
        RawStep st;
        st.id = id;
        if (tok == "d") {
            st.isDel = true;
            int64_t did = 0;
            while (in >> did) {
                if (did == 0) break;
                st.delIds.push_back(did);
            }
            steps.push_back(std::move(st));
            continue;
        }
        int firstLit = std::stoi(tok);
        if (firstLit != 0) {
            st.lits.push_back(firstLit);
            int lit = 0;
            while (in >> lit) {
                if (lit == 0) break;
                st.lits.push_back(lit);
            }
        }
        int64_t h = 0;
        while (in >> h) {
            if (h == 0) break;
            st.hints.push_back(h);
        }
        steps.push_back(std::move(st));
    }
    return true;
}

struct VerifyResult {
    bool ok = false;
    bool hasRat = false;
    int64_t emptyId = 0;
    std::string error;
};

static VerifyResult verifyProof(int numVars, const std::vector<ClauseData> &origClauses,
                                std::vector<RawStep> &steps, bool recordDeps) {
    VerifyResult res;
    std::unordered_map<int64_t, ClauseData> db;
    db.reserve(origClauses.size() + steps.size());
    std::vector<std::vector<int64_t>> occ(static_cast<size_t>(2 * numVars + 4));

    auto registerClause = [&](int64_t id, const ClauseData &cd) {
        db[id] = cd;
        if (!cd.isTaut) {
            for (int lit : cd.lits) {
                occ[litIndex(lit)].push_back(id);
            }
        }
    };

    for (size_t i = 1; i < origClauses.size(); ++i) {
        registerClause(static_cast<int64_t>(i), origClauses[i]);
    }

    std::vector<int8_t> assign(static_cast<size_t>(numVars + 1), 0);
    auto litVal = [&](int lit) -> int8_t {
        int8_t v = assign[std::abs(lit)];
        return lit > 0 ? v : static_cast<int8_t>(-v);
    };
    auto undoTrail = [&](std::vector<int> &trail, size_t mark) {
        while (trail.size() > mark) {
            assign[trail.back()] = 0;
            trail.pop_back();
        }
    };

    auto runRupBlock = [&](const std::vector<int64_t> &hints, std::vector<int> &trail,
                           std::vector<int64_t> &used, bool &conflict, std::string &err) -> bool {
        conflict = false;
        for (int64_t hid : hints) {
            if (hid <= 0) {
                err = "Unexpected non-positive hint inside RUP block: " + std::to_string(hid);
                return false;
            }
            auto it = db.find(hid);
            if (it == db.end() || !it->second.alive) {
                err = "Hint references missing or deleted clause: " + std::to_string(hid);
                return false;
            }
            const ClauseData &hcd = it->second;
            if (hcd.isTaut) continue;
            bool sat = false;
            int unsetCount = 0;
            int unitLit = 0;
            for (int lit : hcd.lits) {
                if (std::abs(lit) > numVars) {
                    err = "Literal out of bounds in clause: " + std::to_string(hid);
                    return false;
                }
                int8_t v = litVal(lit);
                if (v == 1) {
                    sat = true;
                    break;
                }
                if (v == 0) {
                    ++unsetCount;
                    unitLit = lit;
                    if (unsetCount > 1) break;
                }
            }
            if (sat) continue;
            if (unsetCount == 0) {
                if (recordDeps) used.push_back(hid);
                conflict = true;
                return true;
            }
            if (unsetCount == 1) {
                int var = std::abs(unitLit);
                assign[var] = unitLit > 0 ? 1 : -1;
                trail.push_back(var);
                if (recordDeps) used.push_back(hid);
            } else {
                err = "Hint clause not unit or conflicting: " + std::to_string(hid);
                return false;
            }
        }
        return true;
    };

    std::vector<int> trail;
    trail.reserve(static_cast<size_t>(numVars + 1));

    for (RawStep &st : steps) {
        if (st.isDel) {
            for (int64_t did : st.delIds) {
                auto it = db.find(did);
                if (it != db.end()) it->second.alive = false;
            }
            continue;
        }
        if (db.find(st.id) != db.end()) {
            res.error = "Duplicate clause ID: " + std::to_string(st.id);
            return res;
        }
        for (int lit : st.lits) {
            if (std::abs(lit) > numVars) {
                res.error = "Literal out of bounds in step " + std::to_string(st.id);
                return res;
            }
        }

        ClauseData cd;
        canonicalizeLits(st.lits, cd.lits, cd.isTaut);
        st.isTaut = cd.isTaut;
        if (cd.isTaut) {
            registerClause(st.id, cd);
            continue;
        }

        int pivot = st.lits.empty() ? 0 : st.lits[0];
        trail.clear();
        bool baseConflict = false;
        for (int lit : cd.lits) {
            int8_t v = litVal(lit);
            if (v == 1) {
                baseConflict = true;
                break;
            }
            if (v == 0) {
                int var = std::abs(lit);
                assign[var] = lit > 0 ? -1 : 1;
                trail.push_back(var);
            }
        }
        if (baseConflict) {
            undoTrail(trail, 0);
            st.isTaut = true;
            cd.isTaut = true;
            registerClause(st.id, cd);
            continue;
        }

        std::vector<int64_t> firstBlock;
        std::vector<std::pair<int64_t, std::vector<int64_t>>> ratBlocks;
        size_t hi = 0;
        while (hi < st.hints.size() && st.hints[hi] > 0) {
            firstBlock.push_back(st.hints[hi++]);
        }
        while (hi < st.hints.size()) {
            if (st.hints[hi] >= 0) {
                res.error = "Expected negative RAT id in step " + std::to_string(st.id);
                undoTrail(trail, 0);
                return res;
            }
            int64_t rid = -st.hints[hi++];
            std::vector<int64_t> rHints;
            while (hi < st.hints.size() && st.hints[hi] > 0) {
                rHints.push_back(st.hints[hi++]);
            }
            ratBlocks.emplace_back(rid, std::move(rHints));
        }

        bool conflict = false;
        std::vector<int64_t> used;
        std::string err;
        if (!runRupBlock(firstBlock, trail, used, conflict, err)) {
            res.error = "Step " + std::to_string(st.id) + ": " + err;
            undoTrail(trail, 0);
            return res;
        }

        if (conflict) {
            st.isRat = false;
            if (recordDeps) st.usedDeps = std::move(used);
        } else {
            if (ratBlocks.empty()) {
                res.error = "Step " + std::to_string(st.id) + ": RUP failed without conflict";
                undoTrail(trail, 0);
                return res;
            }
            if (pivot == 0) {
                res.error = "Step " + std::to_string(st.id) + ": empty clause cannot use RAT";
                undoTrail(trail, 0);
                return res;
            }
            res.hasRat = true;
            st.isRat = true;
            std::unordered_set<int64_t> checkedRat;
            for (const auto &blk : ratBlocks) {
                int64_t rid = blk.first;
                auto it = db.find(rid);
                if (it == db.end() || !it->second.alive) {
                    res.error = "Step " + std::to_string(st.id) + ": missing RAT target " + std::to_string(rid);
                    undoTrail(trail, 0);
                    return res;
                }
                const ClauseData &rcd = it->second;
                if (rcd.isTaut) continue;
                if (!std::binary_search(rcd.lits.begin(), rcd.lits.end(), -pivot)) {
                    res.error = "Step " + std::to_string(st.id) + ": RAT target " + std::to_string(rid) + " lacks -pivot";
                    undoTrail(trail, 0);
                    return res;
                }
                checkedRat.insert(rid);
                if (recordDeps) used.push_back(rid);
                size_t ratMark = trail.size();
                bool blocked = false;
                for (int lit : rcd.lits) {
                    if (lit == -pivot) continue;
                    int8_t v = litVal(lit);
                    if (v == 1) {
                        blocked = true;
                        break;
                    }
                    if (v == 0) {
                        int var = std::abs(lit);
                        assign[var] = lit > 0 ? -1 : 1;
                        trail.push_back(var);
                    }
                }
                if (!blocked) {
                    bool rConflict = false;
                    if (!runRupBlock(blk.second, trail, used, rConflict, err)) {
                        res.error = "Step " + std::to_string(st.id) + " RAT " + std::to_string(rid) + ": " + err;
                        undoTrail(trail, 0);
                        return res;
                    }
                    if (!rConflict) {
                        res.error = "Step " + std::to_string(st.id) + " RAT " + std::to_string(rid) + ": no conflict";
                        undoTrail(trail, 0);
                        return res;
                    }
                }
                undoTrail(trail, ratMark);
            }
            for (int64_t cid : occ[litIndex(-pivot)]) {
                auto it = db.find(cid);
                if (it == db.end() || !it->second.alive || it->second.isTaut || checkedRat.count(cid)) {
                    continue;
                }
                bool blocked = false;
                for (int lit : it->second.lits) {
                    if (lit != -pivot && litVal(lit) == 1) {
                        blocked = true;
                        break;
                    }
                }
                if (!blocked) {
                    res.error = "Step " + std::to_string(st.id) + ": unchecked active RAT clause " + std::to_string(cid);
                    undoTrail(trail, 0);
                    return res;
                }
            }
            if (recordDeps) st.usedDeps = std::move(used);
        }

        undoTrail(trail, 0);
        registerClause(st.id, cd);
        if (cd.lits.empty()) {
            res.ok = true;
            res.emptyId = st.id;
            return res;
        }
    }

    res.error = "Proof ended without deriving the empty clause";
    return res;
}

static bool writeTrimmed(const std::string &outPath, int64_t numOrig,
                         const std::vector<RawStep> &steps, int64_t emptyId, bool hasRat) {
    std::unordered_map<int64_t, size_t> idToIdx;
    for (size_t i = 0; i < steps.size(); ++i) {
        if (!steps[i].isDel) idToIdx[steps[i].id] = i;
    }

    std::unordered_set<int64_t> needed;
    std::queue<int64_t> work;
    needed.insert(emptyId);
    work.push(emptyId);
    while (!work.empty()) {
        int64_t cur = work.front();
        work.pop();
        auto it = idToIdx.find(cur);
        if (it == idToIdx.end()) continue;
        for (int64_t dep : steps[it->second].usedDeps) {
            if (dep > numOrig && needed.insert(dep).second) {
                work.push(dep);
            }
        }
    }

    std::vector<size_t> keptAddIndices;
    std::unordered_map<int64_t, int64_t> remap;
    int64_t nextId = numOrig + 1;
    for (size_t i = 0; i < steps.size(); ++i) {
        const RawStep &st = steps[i];
        if (!st.isDel && needed.count(st.id)) {
            keptAddIndices.push_back(i);
            remap[st.id] = nextId++;
            if (st.id == emptyId) break;
        }
    }

    auto mapId = [&](int64_t oldId) -> int64_t {
        if (oldId <= numOrig) return oldId;
        auto it = remap.find(oldId);
        return it == remap.end() ? -1 : it->second;
    };

    std::ofstream out(outPath);
    if (!out) {
        std::cerr << "Cannot write trimmed LRAT: " << outPath << "\n";
        return false;
    }

    if (!hasRat) {
        std::unordered_map<int64_t, size_t> lastUse;
        for (size_t pos = 0; pos < keptAddIndices.size(); ++pos) {
            const RawStep &st = steps[keptAddIndices[pos]];
            for (int64_t dep : st.usedDeps) {
                lastUse[dep] = pos;
            }
        }
        std::vector<std::vector<int64_t>> delsAt(keptAddIndices.size());
        for (const auto &kv : lastUse) {
            if (kv.second + 1 < keptAddIndices.size()) {
                int64_t mapped = mapId(kv.first);
                if (mapped > 0) delsAt[kv.second].push_back(mapped);
            }
        }
        for (size_t pos = 0; pos < keptAddIndices.size(); ++pos) {
            const RawStep &st = steps[keptAddIndices[pos]];
            int64_t newId = remap[st.id];
            out << newId;
            for (int lit : st.lits) out << " " << lit;
            out << " 0";
            for (int64_t h : st.usedDeps) {
                int64_t mapped = mapId(h);
                if (mapped > 0) out << " " << mapped;
            }
            out << " 0\n";
            if (!delsAt[pos].empty()) {
                std::sort(delsAt[pos].begin(), delsAt[pos].end());
                out << newId << " d";
                for (int64_t d : delsAt[pos]) out << " " << d;
                out << " 0\n";
            }
        }
    } else {
        std::unordered_set<int64_t> alreadyDel;
        int64_t lastEmittedId = numOrig;
        for (size_t i = 0; i < steps.size(); ++i) {
            const RawStep &st = steps[i];
            if (st.isDel) {
                std::vector<int64_t> keptDels;
                for (int64_t did : st.delIds) {
                    if (alreadyDel.count(did)) continue;
                    int64_t mapped = mapId(did);
                    if (mapped > 0) {
                        keptDels.push_back(mapped);
                        alreadyDel.insert(did);
                    }
                }
                if (!keptDels.empty()) {
                    out << lastEmittedId << " d";
                    for (int64_t d : keptDels) out << " " << d;
                    out << " 0\n";
                }
                continue;
            }
            if (!needed.count(st.id)) continue;
            int64_t newId = remap[st.id];
            out << newId;
            for (int lit : st.lits) out << " " << lit;
            out << " 0";
            size_t hi = 0;
            while (hi < st.hints.size() && st.hints[hi] > 0) {
                int64_t mapped = mapId(st.hints[hi++]);
                if (mapped > 0) out << " " << mapped;
            }
            while (hi < st.hints.size()) {
                int64_t rid = -st.hints[hi++];
                int64_t mappedRid = mapId(rid);
                if (mappedRid > 0) {
                    out << " " << -mappedRid;
                    while (hi < st.hints.size() && st.hints[hi] > 0) {
                        int64_t mappedH = mapId(st.hints[hi++]);
                        if (mappedH > 0) out << " " << mappedH;
                    }
                } else {
                    while (hi < st.hints.size() && st.hints[hi] > 0) {
                        ++hi;
                    }
                }
            }
            out << " 0\n";
            lastEmittedId = newId;
            if (st.id == emptyId) break;
        }
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        std::cerr << "Usage: lratTool check <cnf> <lrat> | trim <cnf> <inLrat> <outLrat>\n";
        return 2;
    }
    std::string mode = argv[1];
    int numVars = 0;
    int64_t numClauses = 0;
    std::vector<ClauseData> origClauses;
    if (!readCnf(argv[2], numVars, numClauses, origClauses)) return 2;

    std::vector<RawStep> steps;
    if (!readLrat(argv[3], steps)) return 2;

    bool doTrim = (mode == "trim");
    if (doTrim && argc < 5) {
        std::cerr << "Missing outLrat path for trim mode\n";
        return 2;
    }
    VerifyResult res = verifyProof(numVars, origClauses, steps, doTrim);
    if (!res.ok) {
        std::cerr << "FAIL " << res.error << "\n";
        return 1;
    }
    if (doTrim) {
        if (!writeTrimmed(argv[4], numClauses, steps, res.emptyId, res.hasRat)) return 2;
    }
    std::cout << "OK HAS_RAT=" << (res.hasRat ? 1 : 0) << " EMPTY_ID=" << res.emptyId << "\n";
    return 0;
}
