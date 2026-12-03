// Build exact, automorphism-averaged rooted coefficient counts from graph6.
// Inputs: k, graph6 file of k-root types, graph6 file of k+2 states, output.
// Output: little-endian uint32 rows (state,type,profile A,profile B,total,edge).
// Profiles are unordered as a pair. Each extension pair has |Aut(type)| votes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using U = uint32_t;
using Graph = std::array<U, 10>;
using Perm = std::array<int, 8>;

std::vector<Graph> read_graphs(const char* filename, int n) {
    std::ifstream in(filename);
    std::vector<Graph> result;
    for (std::string line; std::getline(in, line);) {
        if (line.size() != 1u + (n*(n-1)/2+5)/6 || line[0] != n+63)
            throw std::runtime_error("unexpected graph6 input");
        Graph g{};
        int bit = 0;
        for (int j=1; j<n; ++j) for (int i=0; i<j; ++i, ++bit) {
            if ((line[1+bit/6]-63) & (32 >> (bit%6))) {
                g[i] |= 1u << j; g[j] |= 1u << i;
            }
        }
        result.push_back(g);
    }
    if (result.empty()) throw std::runtime_error("empty graph list");
    return result;
}

template<class Vertices> U induced(const Graph& g, int k, const Vertices& v) {
    U key = 0;
    for (int j=1; j<k; ++j) for (int i=0; i<j; ++i)
        key |= ((g[v[i]] >> v[j]) & 1u) << (j*(j-1)/2+i);
    return key;
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    int k = std::stoi(argv[1]), n=k+2;
    if (k<1 || k>8) return 2;
    auto types = read_graphs(argv[2],k), states = read_graphs(argv[3],n);
    Perm identity{}; std::iota(identity.begin(),identity.end(),0);
    std::vector<Perm> perms;
    Perm p=identity;
    do {perms.push_back(p);} while (std::next_permutation(p.begin(),p.begin()+k));
    struct Match {U type, perm;};
    std::unordered_map<U,Match> lookup;
    std::vector<std::vector<U>> autom(types.size());
    // Table of maps from a profile in input coordinates to representative coordinates.
    std::vector<std::array<uint8_t,256>> mask(perms.size());
    for (U j=0;j<perms.size();++j) for(int a=1;a<(1<<k);++a)
        mask[j][a] = mask[j][a&(a-1)] | (1u << perms[j][__builtin_ctz(a)]);
    for (U t=0;t<types.size();++t) {
        U rep=induced(types[t],k,identity);
        for (U j=0;j<perms.size();++j) {
            U pat=induced(types[t],k,perms[j]);
            auto it=lookup.emplace(pat,Match{t,j}).first;
            if (it->second.type!=t) throw std::runtime_error("duplicate root isomorphism type");
            if (pat==rep) autom[t].push_back(j);
        }
    }
    std::ofstream out(argv[4],std::ios::binary);
    using Histogram = std::map<U,U>;
    std::unordered_map<U,Histogram> orbits;
    for (U h=0;h<states.size();++h) {
        const auto& g=states[h];
        std::map<U,std::array<U,2>> counts;
        for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) {
            Perm roots{}; int r=0;
            for(int v=0;v<n;++v) if(v!=i && v!=j) roots[r++]=v;
            auto [t,pi]=lookup.at(induced(g,k,roots));
            int pa=0,pb=0;
            for(int a=0;a<k;++a) {
                pa |= ((g[i]>>roots[a])&1u)<<a; pb |= ((g[j]>>roots[a])&1u)<<a;
            }
            int a=mask[pi][pa], b=mask[pi][pb];
            if(a>b) std::swap(a,b);
            U key=(t<<16)|(a<<8)|b;
            auto [it,fresh]=orbits.try_emplace(key);
            if(fresh) for(auto perm:autom[t]) {
                U x=mask[perm][a], y=mask[perm][b];
                if(x>y) std::swap(x,y);
                ++it->second[(t<<16)|(x<<8)|y];
            }
            for(auto [pair,votes]:it->second) {
                auto& c=counts[pair]; c[0]+=votes;
                if(g[i] & (1u<<j)) c[1]+=votes;
            }
        }
        for(auto [key,c]:counts) {
            U row[]={h,key>>16,(key>>8)&255,key&255,c[0],c[1]};
            out.write(reinterpret_cast<const char*>(row),sizeof(row));
        }
    }
    if(!out) throw std::runtime_error("coefficient output failed");
    std::cerr << types.size() << " root types, " << states.size() << " states\n";
}
