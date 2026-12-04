// Gate-count enumeration for six essential inputs (C++20, GCC or Clang).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Column = std::uint64_t;
using PairSet = __uint128_t;
using Bank = std::array<Column, 14>;

struct BankHash {
    std::size_t operator()(const Bank& bank) const {
        Column hash = 1469598103934665603ULL;
        for (Column column : bank) {
            if (!column) break;
            hash = (hash ^ column) * 1099511628211ULL;
        }
        return hash;
    }
};

struct Separation { PairSet either, ordered; bool descends; };
struct Gate { int operation; Column left, right, output; };
struct LimitReached {};

class Enumeration {
    Column target;
    std::uint64_t limit;
    std::vector<std::pair<int,int>> pairs;
    PairSet required;
    std::array<int,4> chain{};
    bool has_chain = false;
    std::unordered_map<Column,Separation> separation_cache;
    std::array<std::unordered_set<Bank,BankHash>, 14> visited;

    bool bit(Column column, int row) const { return (column >> row) & 1; }

    Separation separates(Column column) {
        auto found = separation_cache.find(column);
        if (found != separation_cache.end()) return found->second;
        Separation s{};
        for (unsigned i = 0; i < pairs.size(); ++i) {
            auto [p,n] = pairs[i];
            if (bit(column,p) != bit(column,n)) s.either |= PairSet(1) << i;
            if (bit(column,p) && !bit(column,n)) s.ordered |= PairSet(1) << i;
        }
        for (int j = 1; has_chain && j < 4; ++j)
            if (bit(column,chain[j-1]) && !bit(column,chain[j])) s.descends = true;
        separation_cache.emplace(column,s);
        return s;
    }

    int necessary_nots(PairSet ordered, bool descent) const {
        if (has_chain && !descent) return 2;
        return ordered != required;
    }

    void find_chain() {
        std::array<int,6> perm{0,1,2,3,4,5};
        do {
            int row = 0, length = 0;
            for (int i = 0; i <= 6; ++i) {
                if (bit(target,row) == (length % 2 == 0)) {
                    chain[length++] = row;
                    if (length == 4) { has_chain = true; return; }
                }
                if (i < 6) row |= 1 << perm[i];
            }
        } while (std::next_permutation(perm.begin(), perm.end()));
    }

    bool visit(const Bank& bank, int count, int remaining) {
        if (remaining == 0 || count > remaining + 1) return false;
        if (visited[remaining].contains(bank)) return false;
        if (++states > limit) throw LimitReached{};
        std::array<Separation,14> cuts;
        PairSet either = 0, ordered = 0;
        bool descent = false;
        for (int i=0;i<count;++i) {
            cuts[i] = separates(bank[i]);
            either |= cuts[i].either;
            ordered |= cuts[i].ordered;
            descent |= cuts[i].descends;
        }
        if (either != required || count-1+necessary_nots(ordered,descent)>remaining)
            return false;
        for (int i=0;i<count;++i) for (int j=i;j<count;++j) {
            bool unary = i == j;
            if (unary && count == remaining+1) continue;
            PairSet other_either = 0, other_ordered = 0;
            bool other_descent = false;
            Bank others{};
            int other_count = 0;
            for (int k=0;k<count;++k) if (k!=i && k!=j) {
                others[other_count++] = bank[k];
                other_either |= cuts[k].either;
                other_ordered |= cuts[k].ordered;
                other_descent |= cuts[k].descends;
            }
            for (int op = unary ? 2 : 0; op <= (unary ? 2 : 1); ++op) {
                Column a=bank[i], b=bank[j];
                Column z = unary ? ~a : (op == 0 ? a & b : a | b);
                Gate gate{op,a,b,z};
                if (z == target) { witness.push_back(gate); return true; }
                if (!z || !~z || std::binary_search(bank.begin(),bank.begin()+count,z)) continue;
                auto generated = separates(z);
                for (int keep=0;keep<(unary?2:4);++keep) {
                    int next_count=other_count+1+std::popcount(unsigned(keep));
                    if (next_count>remaining) continue;
                    PairSet any=other_either | generated.either;
                    PairSet up=other_ordered | generated.ordered;
                    bool down=other_descent || generated.descends;
                    Bank next=others;
                    int write=other_count;
                    for (int k=0;k<2;++k) if (keep & (1<<k)) {
                        int pin = k==0 ? i : j;
                        next[write++]=bank[pin];
                        any |= cuts[pin].either;
                        up |= cuts[pin].ordered;
                        down |= cuts[pin].descends;
                    }
                    if (any!=required || next_count+necessary_nots(up,down)>remaining) continue;
                    next[write]=z;
                    std::sort(next.begin(),next.begin()+next_count);
                    if (visit(next,next_count,remaining-1)) { witness.push_back(gate); return true; }
                }
            }
        }
        visited[remaining].insert(bank);
        return false;
    }

public:
    Bank raw{};
    std::vector<Gate> witness;
    std::uint64_t states=0;
    Enumeration(Column goal, std::uint64_t budget): target(goal), limit(budget) {
        for (int i=0;i<6;++i) {
            bool essential=false;
            for (int r=0;r<64;++r) {
                if ((r>>i)&1) raw[i] |= Column(1)<<r;
                essential |= bit(target,r) != bit(target,r^(1<<i));
            }
            if (!essential) throw std::invalid_argument("this search requires six essential pins");
        }
        // Only necessary separation tests are sampled. Every returned gate is
        // still evaluated on all 64 rows in the truth column.
        for (int distance=1;distance<=6 && pairs.size()<128;++distance)
            for (int p=0;p<64 && pairs.size()<128;++p) if (bit(target,p))
                for (int n=0;n<64 && pairs.size()<128;++n)
                    if (!bit(target,n) && std::popcount(unsigned(p^n))==distance)
                        pairs.emplace_back(p,n);
        required = pairs.size()==128 ? ~PairSet(0) : (PairSet(1)<<pairs.size())-1;
        find_chain();
    }
    bool solve(int cap) {
        Bank start=raw;
        std::sort(start.begin(),start.begin()+6);
        return visit(start,6,cap);
    }
};

int main(int argc, char** argv) {
    if (argc<3 || argc>4) return 2;
    auto target=std::stoull(argv[1]); int cap=std::stoi(argv[2]);
    if (cap<0 || cap>13) return 2;
    auto limit=argc==4?std::stoull(argv[3]):std::numeric_limits<std::uint64_t>::max();
    Enumeration search(target,limit);
    try {
        if (!search.solve(cap)) { std::cout<<"NO "<<search.states<<"\n"; return 0; }
    } catch (LimitReached&) { std::cout<<"LIMIT "<<search.states<<"\n"; return 0; }
    std::cout<<"YES "<<search.witness.size()<<"\n";
    std::unordered_map<Column,int> wire;
    for (int i=0;i<6;++i) wire[search.raw[i]]=i;
    int index=6;
    for (auto it=search.witness.rbegin();it!=search.witness.rend();++it) {
        std::cout<<it->operation<<" "<<wire.at(it->left)<<" "<<wire.at(it->right)<<"\n";
        wire[it->output]=index++;
    }
}
