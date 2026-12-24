// Four polynomials, 32 evaluation cosets. Each consecutive group of
// 32 threads handles one coefficient across all cosets.
#include "goldilocks.cuh"
#include <vector>
constexpr int RATE = 32;
constexpr int BATCH = 4;

__global__ void scatter(int n, int logn, const Word *in, const Word *powers, Word *out) {
    int i = blockDim.x * blockIdx.x + threadIdx.x;
    int col = i/(RATE*n);
    int k = i/RATE % n;
    int rev = __brev(unsigned(k)) >> (32-logn);
    out[(col*n+rev)*RATE+i%RATE] = product(in[col*n+k],powers[i%(RATE*n)]);
}

__global__ void stage(int h, const Word *tw, Word *out) {
    int i = blockDim.x * blockIdx.x + threadIdx.x;
    int k = (i/RATE) % h;
    int a = i + (i/(h*RATE))*(h*RATE);
    int b = a + h*RATE;
    Word x = out[a], y = product(out[b],tw[h+k]);
    out[a] = sub(x,P-y);
    out[b] = sub(x,y);
}

static void avx(int n, const int *rev, const Word *in, const Word *powers,
                const Word *tw, Word *out) {
    constexpr int cols = RATE/4;
    auto factors = reinterpret_cast<const V *>(powers);
    for (int pol=0;pol<BATCH;++pol) {
        auto v = reinterpret_cast<V *>(out+pol*n*RATE);
        for (int k=0;k<n;++k) {
            V x = _mm256_set1_epi64x(in[pol*n+k]);
            for (int j=0;j<cols;++j)
                v[rev[k]*cols+j] = times_mod(x,factors[k*cols+j]);
        }
        for (int h=1;h<n;h*=2) {
            for (int start=0;start<n;start+=2*h) {
                for (int k=0;k<h;++k) {
                    V w = _mm256_set1_epi64x(tw[h+k]);
                    auto u = v+(start+k)*cols;
                    for (int j=0;j<cols;++j) {
                        V x=u[j], y=times_mod(u[j+h*cols],w);
                        u[j]=minus_mod(x,_mm256_sub_epi64(_mm256_set1_epi64x(P),y));
                        u[j+h*cols]=minus_mod(x,y);
                    }
                }
            }
        }
    }
}

int main() {
    std::puts("rows,avx2_lde_us,resident_lde_us,round_trip_lde_us");
    for (int n : {64,1024,8192}) {
        int logn=0;
        while ((1<<logn)<n) ++logn;
        std::vector<int> rev(n);
        for (int i=1;i<n;++i) rev[i]=rev[i>>1]/2+(i&1)*(n/2);
        int inputs=n*BATCH, size=inputs*RATE, tables=n*(RATE+1);
        Word *host, *device;
        check(cudaMallocHost(&host,(inputs+tables+size)*sizeof(Word)));
        check(cudaMalloc(&device,(inputs+tables+size)*sizeof(Word)));
        if (std::fread(host,sizeof(Word),inputs+tables,stdin)!=size_t(inputs+tables)) return 1;
        std::vector<Word> expected(size);
        if (std::fread(expected.data(),sizeof(Word),size,stdin)!=size_t(size)) return 1;
        Word *factors=host+inputs, *out=factors+tables;
        Word *dp=device+inputs, *dst=dp+tables;
        auto verify=[&](){
            for (int i=0;i<size;++i) {
                if (out[i]!=expected[i]) {
                    std::fprintf(stderr,"LDE mismatch n=%d i=%d\n",n,i);
                    std::exit(3);
                }
            }
        };
        double cpu=median(1,[&](int){
            avx(n,rev.data(),host,factors,factors+n*RATE,out);
        });
        verify();
        // Fixed-domain tables are uploaded once. Transfers include all
        // coefficients in and every evaluation out, using pinned buffers.
        check(cudaMemcpy(dp,factors,tables*sizeof(Word),cudaMemcpyHostToDevice));
        auto copy_in=[&](){check(cudaMemcpy(device,host,inputs*sizeof(Word),cudaMemcpyHostToDevice));};
        auto copy_out=[&](){check(cudaMemcpy(out,dst,size*sizeof(Word),cudaMemcpyDeviceToHost));};
        auto launch=[&](){
            scatter<<<size/256,256>>>(n,logn,device,dp,dst);
            for (int h=1;h<n;h*=2)
                stage<<<size/512,256>>>(h,dp+n*RATE,dst);
        };
        copy_in();
        launch();
        check(cudaDeviceSynchronize());
        double resident=median(8,[&](int r){
            while(r--) launch();
            check(cudaDeviceSynchronize());
        });
        copy_out();
        verify();
        double trip=median(1,[&](int){copy_in();launch();copy_out();});
        verify();
        std::printf("%d,%.3f,%.3f,%.3f\n",n,cpu,resident,trip);
        check(cudaFree(device));
        check(cudaFreeHost(host));
    }
}
