/* Integer-only replay of shared FK random maps. No RNG or stationary-law code. */
#include <stdint.h>
#include <stddef.h>

#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif

#if defined(_WIN32)
/* This DLL has no CRT, TLS, heap or static initialization. PE still needs
   an entry routine when linked by Zig/LLD on this MSVC target. */
int _DllMainCRTStartup(void *module, unsigned long reason, void *reserved) {
    (void)module;(void)reason;(void)reserved;return 1;
}
#endif

API int osc_cftp_abi(void) { return 1; }

static int connected(const uint8_t *state, int32_t edge, int32_t n,
                     const int32_t *ends, const int32_t *offsets,
                     const int32_t *neighbors, const int32_t *adj_edges,
                     uint32_t *seen, uint32_t *stamp, int32_t *stack,
                     uint64_t *visits, uint64_t visit_cap) {
    int32_t start = ends[2*(size_t)edge], target = ends[2*(size_t)edge+1];
    if (++*stamp == 0) {
        volatile uint32_t *clear=seen;
        for (int32_t i=0;i<n;++i) clear[i]=0;
        *stamp=1;
    }
    size_t top=0;
    stack[top++]=start; seen[start]=*stamp;
    while (top) {
        int32_t a=stack[--top];
        for (int32_t k=offsets[a]; k<offsets[a+1]; ++k) {
            if (*visits>=visit_cap) return -1;
            ++*visits;
            int32_t e=adj_edges[k],b=neighbors[k];
            if (e==edge || !state[e]) continue;
            if (b==target) return 1;
            if (seen[b]!=*stamp) { seen[b]=*stamp; stack[top++]=b; }
        }
    }
    return 0;
}

/* Return 0=success,1=update cap,2=connectivity cap,3=invalid input.
   Inputs/outputs are caller-owned contiguous integer/byte arrays. Map updates
   lower then upper in the same order as the Python reference implementation. */
API int osc_cftp_replay(int32_t n, int32_t m, const int32_t *ends,
                       const int32_t *offsets, const int32_t *neighbors,
                       const int32_t *adj_edges, uint64_t count,
                       const int32_t *event_edges, const uint8_t *event_tiers,
                       uint8_t *lower, uint8_t *upper,
                       uint64_t *updates, uint64_t update_cap,
                       uint64_t *visits, uint64_t visit_cap,
                       uint32_t *seen,int32_t *stack) {
    if (n<1 || m<1 || !ends || !offsets || !neighbors || !adj_edges ||
        !event_edges || !event_tiers || !lower || !upper || !updates || !visits || !seen || !stack)
        return 3;
    volatile uint32_t *clear=seen;
    for (int32_t i=0;i<n;++i) clear[i]=0;
    volatile uint8_t *lo=lower,*hi=upper;
    for (int32_t i=0;i<m;++i) {lo[i]=0;hi[i]=1;}
    uint32_t stamp=0;int answer=0;
    for (uint64_t i=0;i<count && !answer;++i) {
        int32_t edge=event_edges[i];uint8_t tier=event_tiers[i];
        if (edge<0 || edge>=m || tier>2) {answer=3;break;}
        for (int side=0;side<2;++side) {
            if (*updates>=update_cap) {answer=1;break;}
            ++*updates;
            uint8_t *state=side ? upper : lower;
            int open=tier==2;
            if (tier==1) {
                int c=connected(state,edge,n,ends,offsets,neighbors,adj_edges,
                                seen,&stamp,stack,visits,visit_cap);
                if (c<0) {answer=2;break;}
                open=c;
            }
            state[edge]=(uint8_t)open;
        }
    }
    return answer;
}
