// Four CRC hypotheses in parallel. Generate residues by powers of x directly.
// Count distinct reconstructed frames/blocks by their common stabilizer sizes.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#ifdef _WIN32
#include <cstdio>
#include <fcntl.h>
#include <io.h>
#endif

using U=std::uint32_t;
using W=std::uint64_t;
using Frame=std::array<U,4>;
constexpr std::array<U,4> gens{0x10117,0x11021,0x18005,0x1002d};
constexpr std::array<int,4> lens{2,3,4,8};
struct Stats {W single=0,pair=0,windows[4]{},maps[4]{},hist[25]{},pair_hist[25]{};};
int main() {
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) == -1) return 2;
#endif
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    W lut[4][3][256]{};
    for(int j=0;j<4;++j) {
        std::array<U,96> residues{};U x=1;
        for(U& v:residues) {
            v=x;x<<=1;if(x>>16) x^=gens[j];
        }
        for(int i=0;i<4;++i) for(int b=0;b<24;++b) for(U v=0;v<256;++v)
            if((v>>(b%8))&1) lut[i][b/8][v]^=W(residues[24*(3-i)+b])<<(16*j);
    }
    std::array<Frame,24> orders;Frame p{0,1,2,3};unsigned count=0;
    do {orders[count++]=p;} while(std::next_permutation(p.begin(),p.end()));
    W n=0;std::array<Stats,4> stats{};
    U ring[4][8]{},unchanged[8]{};
    std::array<unsigned char,12> raw{};
    while(std::cin.read(reinterpret_cast<char*>(raw.data()),12)) {
        Frame word{};W mat[4][4];U ok[4]{},same=0;
        for(unsigned i=0;i<4;++i) {
            U a=raw[3*i],b=raw[3*i+1],c=raw[3*i+2];
            word[i]=a|(b<<8)|(c<<16);
            for(int pos=0;pos<4;++pos) mat[pos][i]=lut[pos][0][a]^lut[pos][1][b]^lut[pos][2][c];
        }
        W src=mat[0][0]^mat[1][1]^mat[2][2]^mat[3][3];
        for(unsigned t=1;t<24;++t) {
            auto [a,b,c,d]=orders[t];
            W diff=src^mat[0][a]^mat[1][b]^mat[2][c]^mat[3][d];
            if(!((diff-0x0001000100010001ULL)&~diff&0x8000800080008000ULL)) continue;
            U bit=1u<<t;
            if(Frame{word[a],word[b],word[c],word[d]}==word) same|=bit;
            for(int j=0;j<4;++j) if(((diff>>(16*j))&65535)==0) ok[j]|=bit;
        }
        unsigned slot=n%8;
        unchanged[slot]=same;
        for(int j=0;j<4;++j) {
            auto& s=stats[j];
            auto classify=[](U valid,U identical) {
                unsigned k=1+std::popcount(valid),den=1+std::popcount(identical);
                if(k%den) throw std::runtime_error("stabilizer must divide orbit");
                return k/den;
            };
            ring[j][slot]=ok[j];
            unsigned size=classify(ok[j],same);
            ++s.hist[size];s.single+=std::bit_width(size-1);
            if(n%2==1) {
                unsigned last=(n-1)%8;
                size=classify(ok[j]&ring[j][last],same&unchanged[last]);
                ++s.pair_hist[size];s.pair+=std::bit_width(size-1);
            }
            U valid=ok[j],identical=same;
            for(int k=2;k<=8 && valid && W(k)<=n+1;++k) {
                unsigned last=(n+1-k)%8;
                valid &= ring[j][last];identical &= unchanged[last];
                for(unsigned a=0;a<lens.size();++a) if(k==lens[a] && valid) {
                    ++s.maps[a];if(valid & ~identical) ++s.windows[a];
                }
            }
        }
        ++n;
    }
    if(!std::cin.eof() || std::cin.gcount()) {
        std::cerr << "expected complete 12-byte PCM frames\n";
        return 2;
    }
    std::cout<<"{\"frames\":"<<n<<",\"polynomials\":{";
    for(int j=0;j<4;++j) {
        auto s=stats[j];
        if(n%2) {
            unsigned last=(n-1)%8;
            U size=(1+std::popcount(ring[j][last]))/(1+std::popcount(unchanged[last]));
            ++s.pair_hist[size];s.pair+=std::bit_width(size-1);
        }
        if(j) std::cout<<",";
        std::cout<<"\"0x"<<std::hex<<gens[j]<<std::dec<<"\":{\"single_bits\":"<<s.single<<",\"pair_bits\":"<<s.pair;
        auto hist=[](const W* counts) {
            std::cout<<"{";bool first=true;
            for(unsigned i=1;i<=24;++i) if(counts[i]) {
                if(!first) std::cout<<",";
                first=false;
                std::cout<<"\""<<i<<"\":"<<counts[i];
            }
            std::cout<<"}";
        };
        std::cout<<",\"single_hist\":";hist(s.hist);std::cout<<",\"pair_hist\":";hist(s.pair_hist);
        std::cout<<",\"windows\":[";
        for(int k=0;k<4;++k) {
            if(k) std::cout<<",";
            std::cout<<"["<<s.maps[k]<<","<<s.windows[k]<<"]";
        }
        std::cout<<"]}";
    }
    std::cout<<"}}\n";
}
