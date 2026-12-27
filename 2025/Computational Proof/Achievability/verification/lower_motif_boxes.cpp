// Exact outward-rounded tests for two or three principal discs per period.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Int=std::int64_t;
struct Point { int x,y; };
struct Case { int area,a,b,c,d,lo,hi,required; };
int mod(int x,int p) {return (x%p+p)%p;}
Int sq(Int x) {return x*x;}
constexpr int scale=4096;

bool packing_possible(Case t,int g) {
    // Grid nodes are expressed in the reduced period basis. Offsets from
    // a node have half-width 1/(2g), or 1/g for a difference of two offsets.
    std::vector<Point> locations;
    std::vector<bool> between(g*g);
    for (int i=0;i<g;++i) for (int j=0;j<g;++j) {
        bool possible[2]={true,true};
        for (int a=0;a<=1;++a) for (int b=0;b<=1;++b) {
            int x=2*((i-a*g)*t.a+(j-b*g)*t.c);
            int y=2*((i-a*g)*t.b+(j-b*g)*t.d);
            for(int e=1;e<=2;++e) {
                Int upper=0;
                for(int p : {-e,e}) for(int q : {-e,e})
                    upper=std::max(upper,sq(x+p*t.a+q*t.c)+sq(y+p*t.b+q*t.d));
                if(scale*upper<16LL*t.lo*sq(g)) possible[e-1]=false;
            }
        }
        if(possible[0]) locations.push_back({i,j});
        between[i*g+j]=possible[1];
    }
    if(!locations.empty() && between[0]) return true;
    for(std::size_t i=1;i<locations.size();++i) for(std::size_t j=0;j<i;++j) {
        int x=mod(locations[i].x-locations[j].x,g);
        int y=mod(locations[i].y-locations[j].y,g);
        if(between[x*g+y]) return true;
    }
    return false;
}

using Mask=std::array<std::uint64_t,16>;
struct Position {int x,y,phase,count;};
int count_sites(const Mask& m) {
    int n=0;
    for(auto word:m) n+=std::popcount(word);
    return n;
}
class Coverage {
    Case t;
    int g,orbits,h,w,shear=0,pitch;
    std::vector<std::vector<Point>> footprints;
    std::vector<int> counts;
    int site_index(int x,int y) const {
        int row=mod(y,h);
        return row*w+mod(x-(y-row)/h*shear,w);
    }
    int box_index(int x,int y) const {
        int row=mod(y,g*h);
        return row*pitch+mod(x-(y-row)/h*shear,pitch);
    }
    void add(Mask& m,const Position& p) const {
        for(auto v:footprints[p.phase]) {
            int s=site_index(v.x+p.x/g,v.y+p.y/g);
            m[s/64]|=std::uint64_t(1)<<(s%64);
        }
    }
public:
    Coverage(Case data,int divisions,int k): t(data),g(divisions),orbits(k),
        h(std::gcd(t.b,t.d)),w(t.area/h),pitch(w*g),footprints(g*g),counts(g*g) {
        if(t.area>1024) throw std::runtime_error("period area exceeds site-mask capacity");
        while((shear*t.d-h*t.c)%t.area || (t.a*h-t.b*shear)%t.area) ++shear;
    }
    bool possible() {
        // All received upper endpoints are at most 100. The extra site margin
        // includes the full phase square [0,1]^2 and its boundary.
        for(int fx=0;fx<g;++fx) for(int fy=0;fy<g;++fy) {
            int id=fx*g+fy;
            for(int x=-12;x<=12;++x) for(int y=-12;y<=12;++y) {
                int dx=std::max({0,fx-g*x,g*x-fx-1}),dy=std::max({0,fy-g*y,g*y-fy-1});
                if(scale*(sq(dx)+sq(dy))<=t.hi*sq(g)) footprints[id].push_back({x,y});
            }
            Mask mask{};
            add(mask,{fx,fy,id,0});
            counts[id]=count_sites(mask);
        }
        if(orbits*(*std::max_element(counts.begin(),counts.end()))<t.required) return false;
        std::vector<bool> allowed(t.area*g*g,true);
        int reach=21*g+1;
        for(int x=-reach;x<=reach;++x) for(int y=-reach;y<=reach;++y)
            if(scale*(sq(std::abs(x)+1)+sq(std::abs(y)+1))<4LL*t.lo*sq(g))
                allowed[box_index(x,y)]=false;
        std::vector<Point> shifts;
        for(int i=0;i<int(allowed.size());++i) if(allowed[i]) shifts.push_back({i%pitch,i/pitch});
        for(int fx=0;fx<g;++fx) for(int fy=0;fy<g;++fy) {
            int phase=fx*g+fy, root_count=counts[phase];
            if(orbits*root_count<t.required) continue;
            Mask root{};
            add(root,{fx,fy,phase,root_count});
            std::vector<Position> choices;
            for(auto shift:shifts) {
                int id=box_index(fx+shift.x,fy+shift.y),x=id%pitch,y=id/pitch;
                int p=(x%g)*g+y%g, n=counts[p];
                if(n<=root_count && n+(orbits-1)*root_count>=t.required)
                    choices.push_back({x,y,p,n});
            }
            std::sort(choices.begin(),choices.end(),[](auto p,auto q) {return p.count>q.count;});
            for(std::size_t i=0;i<choices.size();++i) {
                auto p=choices[i]; Mask pair=root; add(pair,p);
                int n=count_sites(pair);
                if(orbits==2) {
                    if(n>=t.required) return true;
                } else if(n+p.count>=t.required) {
                    for(std::size_t j=i+1;j<choices.size();++j) {
                        auto q=choices[j];
                        if(n+q.count<t.required) break;
                        if(!allowed[box_index(p.x-q.x,p.y-q.y)]) continue;
                        Mask triple=pair; add(triple,q);
                        if(count_sites(triple)>=t.required) return true;
                    }
                }
            }
        }
        return false;
    }
};
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    bool packing=std::string(argv[1])=="packing";
    int g=std::stoi(argv[2]),k=std::stoi(argv[3]); Case t;
    while(std::cin>>t.area>>t.a>>t.b>>t.c>>t.d>>t.lo>>t.hi>>t.required) {
        if(t.hi>100*scale || t.lo<0 || t.hi<t.lo) return 3;
        if(packing ? packing_possible(t,g) : Coverage(t,g,k).possible())
            std::cout<<t.area<<' '<<t.a<<' '<<t.b<<' '<<t.c<<' '<<t.d<<' '
                     <<t.lo<<' '<<t.hi<<' '<<t.required<<'\n';
    }
}
