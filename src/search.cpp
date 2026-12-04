// Enumerate every full odd degree-16 generator for four 24-bit words.
// Each successful row is an explicit supplementary CRC of minimum possible
// width. A missing sparse witness is written as zero for follow-up.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <vector>

using U = std::uint64_t;
using Pairs = std::array<int,4>;
constexpr std::array<Pairs,7> spaces{{
    {0,1,0,2},{0,1,0,3},{0,2,0,3},{1,2,1,3},
    {0,1,2,3},{0,2,1,3},{0,3,1,2}
}};
using Table = std::array<std::array<U,48>,7>;
Table table(U gen) {
    unsigned width=std::bit_width(gen)-1;
    U top=U(1)<<width;
    std::array<U,96> powers{};
    U x=1;
    for(U& v:powers) {
        v=x;
        x <<= 1;
        if(x&top) x ^= gen;
    }
    Table result{};
    for(unsigned s=0;s<spaces.size();++s) {
        auto [i,j,k,l]=spaces[s];
        for(int b=0;b<24;++b) {
            result[s][2*b]=powers[(3-i)*24+b]^powers[(3-j)*24+b];
            result[s][2*b+1]=powers[(3-k)*24+b]^powers[(3-l)*24+b];
        }
    }
    return result; // unaugmented residues; multiplying by x^width is invertible
}
int rank(const std::array<U,48>& a) {
    std::array<U,64> pivots{};
    int count=0;
    for(U v:a) while(v) {
        unsigned i=std::bit_width(v)-1;
        if(!pivots[i]) {pivots[i]=v;++count;break;}
        v ^= pivots[i];
    }
    return count;
}
bool separates(const Table& old,const Table& add) {
    for(unsigned s=0;s<spaces.size();++s) {
        std::array<U,48> joined;
        for(int i=0;i<48;++i) joined[i]=(add[s][i]<<16)|old[s][i];
        if(rank(joined)!=48) return false;
    }
    return true;
}
struct Entry { U gen; Table add; };
int main() {
    std::map<int,std::vector<Entry>> candidates;
    std::cout<<"generator,min_existing_rank,linear_lower_bits,additional_crc,attempts\n";
    for(U g=0x10001;g<0x20000;g+=2) {
        Table old=table(g);
        int minimum=16;
        for(auto& s:old) minimum=std::min(minimum,rank(s));
        int width=48-minimum;
        auto& entries=candidates[width];
        if(entries.empty()) {
            U base=(U(1)<<width)|1;
            auto add=[&](U h) { entries.push_back({h,table(h)}); };
            add(base);
            for(int i=1;i<width;++i) add(base|(U(1)<<i));
            for(int i=1;i<width;++i) for(int j=i+1;j<width;++j)
                add(base|(U(1)<<i)|(U(1)<<j));
            // Deterministic sparse five-term polynomials concentrated at low exponents.
            for(int i=1;i<12;++i) for(int j=i+1;j<14;++j) for(int k=j+1;k<16;++k)
                add(base|(U(1)<<i)|(U(1)<<j)|(U(1)<<k));
        }
        U solution=0;
        unsigned attempts=0;
        for(const Entry& e:entries) {
            ++attempts;
            if(separates(old,e.add)) {solution=e.gen;break;}
        }
        if(!solution) {
            std::mt19937_64 rng(g);
            U top=U(1)<<width;
            for(unsigned trial=0;trial<20000;++trial) {
                U h=top|(rng()&(top-1))|1;
                ++attempts;
                if(separates(old,table(h))) {solution=h;break;}
            }
        }
        std::cout<<std::hex<<g<<','<<std::dec<<minimum<<','<<width<<','<<std::hex<<solution
                 <<','<<std::dec<<attempts<<'\n';
    }
}
