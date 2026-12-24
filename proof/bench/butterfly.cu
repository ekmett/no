// Isolated Goldilocks butterfly, in Winterfell's Montgomery representation.
// Each lane computes (x + y*w, x - y*w). No bit reversal or twiddle generation.
#include "goldilocks.cuh"
constexpr int MAX_N = 1 << 20;

__global__ void butterfly(int n, const Word *in, Word *out) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    Word x = in[i], y = in[n+i], w = in[2*n+i];
    Word t = product(y,w);
    out[i] = sub(x, P - t);
    out[n+i] = sub(x, t);
}

[[gnu::noinline]] static void packed(int n, const Word *in, Word *out) {
    auto src = reinterpret_cast<const V *>(in);
    auto dst = reinterpret_cast<V *>(out);
    const int len = n/4;
    for (int i=0; i<len; ++i) {
        V x = src[i], t = times_mod(src[len+i],src[2*len+i]);
        dst[i] = minus_mod(x,_mm256_sub_epi64(_mm256_set1_epi64x(P),t));
        dst[len+i] = minus_mod(x,t);
    }
}

static void verify(int n, const Word *ref, const Word *actual) {
    for (int i=0; i<2*n; ++i) {
        if (actual[i] != ref[3*MAX_N+(i/n)*MAX_N+i%n]) {
            std::fprintf(stderr,"mismatch at %d, n=%d\n",i,n);
            std::exit(3);
        }
    }
}
int main() {
    static Word ref[5*MAX_N];
    if (std::fread(ref,sizeof(Word),5*MAX_N,stdin) != 5*MAX_N) return 1;
    Word *host, *device;
    check(cudaMallocHost(&host,5*MAX_N*sizeof(Word)));
    check(cudaMalloc(&device,5*MAX_N*sizeof(Word)));
    std::puts("count,avx2_us,resident_us,round_trip_us");
    for (int n : {64,1024,32768,262144,MAX_N}) {
        for (int j=0;j<3;++j) std::copy_n(ref+j*MAX_N,n,host+j*n);
        Word *out=host+3*n;
        int reps=std::min(1024,MAX_N/n);
        double avx=median(reps,[&](int r){
            while (r--) {
                packed(n,host,out);
                asm volatile("" ::: "memory");
            }
        });
        verify(n,ref,out);
        auto launch=[&](){butterfly<<<(n+255)/256,256>>>(n,device,device+3*n);};
        auto copy_in=[&](){check(cudaMemcpy(device,host,3*n*sizeof(Word),cudaMemcpyHostToDevice));};
        auto copy_out=[&](){check(cudaMemcpy(out,device+3*n,2*n*sizeof(Word),cudaMemcpyDeviceToHost));};
        copy_in();
        launch();
        check(cudaDeviceSynchronize());
        double resident=median(std::max(16,reps),[&](int r){
            while (r--) launch();
            check(cudaDeviceSynchronize());
        });
        copy_out();
        verify(n,ref,out);
        double trip=median(1,[&](int){copy_in();launch();copy_out();});
        verify(n,ref,out);
        std::printf("%d,%.3f,%.3f,%.3f\n",n,avx,resident,trip);
    }
    check(cudaFreeHost(host));
    check(cudaFree(device));
}
