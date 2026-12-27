// Exact orbit and lattice-site counts for the unshifted three-radius family.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

using Int = std::int64_t;

Int root(Int n) {
    Int k = static_cast<Int>(std::sqrt(static_cast<long double>(n)));
    while (k + 1 <= n / (k + 1)) ++k;
    while (k && k > n / k) --k;
    return k;
}
Int floor_div(Int x, Int n) { return x / n - (x % n < 0); }
Int ceil_div(Int x, Int n) { return -floor_div(-x,n); }
Int mod(Int x, Int n) { return x - n*floor_div(x,n); }

struct Interval { Int lo, hi; };
struct Row {
    std::array<Interval,8> intervals{};
    int count = 0;
    Int size() const {
        Int sum = 0;
        for (int i=0; i<count; ++i) sum += intervals[i].hi - intervals[i].lo;
        return sum;
    }
    void add(Int lo, Int hi, Int period) {
        Int length = hi-lo;
        if (length <= 0) return;
        if (length >= period) { intervals[count++] = {0,period}; return; }
        lo = mod(lo,period);
        intervals[count++] = {lo,std::min(period,lo+length)};
        if (lo+length > period) intervals[count++] = {0,lo+length-period};
    }
    void merge() {
        std::sort(intervals.begin(),intervals.begin()+count,
                  [](Interval a,Interval b) {return a.lo < b.lo;});
        int used = 0;
        for (int i=0; i<count; ++i) {
            if (used && intervals[i].lo <= intervals[used-1].hi)
                intervals[used-1].hi = std::max(intervals[used-1].hi,intervals[i].hi);
            else intervals[used++] = intervals[i];
        }
        count = used;
    }
};
Int intersection(const Row& a, const Row& b) {
    Int total = 0;
    for (int i=0;i<a.count;++i) for (int j=0;j<b.count;++j)
        total += std::max<Int>(0,std::min(a.intervals[i].hi,b.intervals[j].hi)
                                -std::max(a.intervals[i].lo,b.intervals[j].lo));
    return total;
}

int main(int argc, char** argv) {
    Int m = argc>1 ? std::stoll(argv[1]) : 1000000;
    if (m<1 || m>4000000) throw std::invalid_argument("m must be in 1..4000000");
    Int phase_x=argc>2 ? std::stoll(argv[2]) : 0;
    Int phase_y=argc>3 ? std::stoll(argv[3]) : 0;
    if (phase_x<0 || phase_x>=6 || phase_y<0 || phase_y>=5)
        throw std::invalid_argument("phase representatives are 0..5 by 0..4");
    Int n=root(3*m*m)+1, r=30*m, h=30*n, area=2*r*h;
    Int period=r/3, rows=h/5;
    Int cut=4*r*r+34+root(544*r*r);
    auto removed = [&](Int j) {
        Row result;
        for (int layer=0;layer<=1;++layer) {
            Int dy=1+10*j-2*layer*h-2*phase_y, available=cut-dy*dy;
            if (available<0) continue;
            Int span=root(available), offset=1+6*j-2*layer*r-2*phase_x;
            result.add(ceil_div(-span-offset,12),floor_div(span-offset,12)+1,period);
        }
        result.merge();
        return result;
    };
    Int erased=0, transitions=0;
    Row last=removed(0);
    for (Int j=0;j<rows;++j) {
        Row next=removed(j+1), shifted;
        for (int i=0;i<next.count;++i)
            shifted.add(next.intervals[i].lo+1,next.intervals[i].hi+1,period);
        shifted.merge();
        erased += last.size();
        transitions += 2*(last.size()+next.size()-intersection(last,next)-intersection(last,shifted));
        last=next;
    }
    // The two horizontal antipodes count as a single lattice class.
    Int large_sites=2*r;
    for (Int y=1;y<=r;++y) large_sites+=4*root(r*r-y*y)+2;
    Int kept=area/30-erased, repairs=30*erased-transitions/2-large_sites;
    if (transitions%2 || kept<0 || repairs<0) throw std::runtime_error("inconsistent counts");
    Int discs=1+kept+repairs;
    std::cout << area << ' ' << discs << ' ' << kept << ' ' << repairs << ' '
              << large_sites << ' ' << erased << ' ' << transitions << '\n';
}
