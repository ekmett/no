// Compare pushing trace columns with shipping a small straight-line tape.
// Warm fixed-domain tables. No proof commitments are timed here.
#include "goldilocks.cuh"
#include <vector>

constexpr int RATE=32;
constexpr int OPS=13;
constexpr int FULL=OPS+2;
__constant__ uchar4 tape[OPS];

__device__ Word run(Word x, Word y) {
    Word z=0;
    #pragma unroll 1
    for (int i=0;i<OPS;++i) {
        const uchar4 op=tape[i];
        Word l=op.y==0 ? x : (op.y==1 ? y : z);
        Word r=op.z==0 ? x : (op.z==1 ? y : z);
        Word v=op.x==0 ? sub(l,P-r) : product(l,r);
        if (op.w==0) x=v;
        if (op.w==1) y=v;
        if (op.w==2) z=v;
    }
    return z;
}

__global__ void boundary(int n,Word *trace) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    trace[2*n+i]=run(trace[i],trace[n+i]);
}

__global__ void reverse_rows(int n,int logn,const Word *trace,Word *coeff) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    coeff[(i/n)*n+(__brev(unsigned(i%n))>>(32-logn))]=trace[i];
}

__global__ void inverse(int h,const Word *tw,Word *coeff) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    int a=i+(i/h)*h;
    Word x=coeff[a],y=product(coeff[a+h],tw[h+i%h]);
    coeff[a]=sub(x,P-y);
    coeff[a+h]=sub(x,y);
}

__global__ void scale(int n,int logn,const Word *coeff,const Word *powers,Word *out) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    int rev=__brev(unsigned((i/RATE)%n))>>(32-logn);
    Word v=product(coeff[i/RATE],powers[n*(RATE+2)+RATE]);
    out[(i/(n*RATE)*n+rev)*RATE+i%RATE]=product(v,powers[i%(n*RATE)]);
}

__global__ void forward(int h,const Word *tw,Word *out) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    int a=i+(i/(h*RATE))*(h*RATE);
    int b=a+h*RATE;
    Word x=out[a],y=product(out[b],tw[h+(i/RATE)%h]);
    out[a]=sub(x,P-y);
    out[b]=sub(x,y);
}

__global__ void residual(int size,int cols,const Word *out,const Word *zi,Word *q) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    Word m=cols==3 ? run(out[i],out[size+i])
                   : product(out[(cols-3)*size+i],out[(cols-2)*size+i]);
    q[i]=product(sub(m,out[(cols-1)*size+i]),zi[i%RATE]);
}

static void read(void *data,size_t bytes) {
    if (std::fread(data,1,bytes,stdin)!=bytes) std::exit(1);
}
int main() {
    uchar4 code[OPS];
    read(code,sizeof(code));
    std::puts("rows,uploaded,transformed,h2d_bytes,d2h_bytes,resident_us,round_trip_us");
    for (int n : {512,8192,32768}) {
        int logn=0;
        while ((1<<logn)<n) ++logn;
        int size=n*RATE, tables=n*(RATE+2)+RATE+1;
        std::vector<Word> source(n*FULL), factors(tables), expected(2*size);
        read(source.data(),source.size()*sizeof(Word));
        read(factors.data(),factors.size()*sizeof(Word));
        read(expected.data(),expected.size()*sizeof(Word));
        Word *host,*trace,*coeff,*powers,*out,*quot;
        check(cudaMallocHost(&host,(n*FULL+2*size)*sizeof(Word)));
        check(cudaMalloc(&trace,n*FULL*sizeof(Word)));
        check(cudaMalloc(&coeff,n*FULL*sizeof(Word)));
        check(cudaMalloc(&powers,tables*sizeof(Word)));
        check(cudaMalloc(&out,FULL*size*sizeof(Word)));
        check(cudaMalloc(&quot,size*sizeof(Word)));
        check(cudaMemcpy(powers,factors.data(),tables*sizeof(Word),cudaMemcpyHostToDevice));
        Word *result=host+n*FULL;
        auto verify=[&](int cols){
            check(cudaMemcpy(result,out+(cols-1)*size,size*sizeof(Word),cudaMemcpyDeviceToHost));
            for(int i=0;i<2*size;++i) {
                if (result[i]!=expected[i]) {
                    std::fprintf(stderr,"Mismatch: n=%d cols=%d i=%d\n",n,cols,i);
                    std::exit(3);
                }
            }
        };
        // Full tape, two final linear forms plus input and product, three
        // materialized boundary columns, or just x and y with a device tape.
        for (int upload : {FULL,5,3,2}) {
            const int cols=std::max(3,upload);
            const int bytes=upload*n*sizeof(Word);
            std::copy_n(source.data(),2*n,host);
            if (upload>2)
                std::copy_n(source.data()+(FULL-upload+2)*n,(upload-2)*n,host+2*n);
            auto copy_in=[&](){
                check(cudaMemcpy(trace,host,bytes,cudaMemcpyHostToDevice));
                if (cols==3) check(cudaMemcpyToSymbol(tape,code,sizeof(code)));
            };
            auto launch=[&](){
                if (upload==2) boundary<<<n/256,256>>>(n,trace);
                reverse_rows<<<cols*n/256,256>>>(n,logn,trace,coeff);
                for (int h=1;h<n;h*=2)
                    inverse<<<cols*n/512,256>>>(h,powers+n*(RATE+1),coeff);
                scale<<<cols*size/256,256>>>(n,logn,coeff,powers,out);
                for (int h=1;h<n;h*=2)
                    forward<<<cols*size/512,256>>>(h,powers+n*RATE,out);
                residual<<<size/256,256>>>(size,cols,out,powers+n*(RATE+2),quot);
            };
            auto copy_out=[&](){
                check(cudaMemcpy(result+size,quot,size*sizeof(Word),cudaMemcpyDeviceToHost));
            };
            copy_in();
            launch();
            copy_out();
            verify(cols);
            double resident=median(4,[&](int r){
                while (r--) launch();
                check(cudaDeviceSynchronize());
            });
            double trip=median(1,[&](int){copy_in();launch();copy_out();});
            verify(cols);
            std::printf("%d,%d,%d,%zu,%zu,%.3f,%.3f\n",n,upload,cols,
                bytes+(cols==3?sizeof(code):0),size*sizeof(Word),resident,trip);
        }
        check(cudaFreeHost(host));
        for (Word *p : {trace,coeff,powers,out,quot}) check(cudaFree(p));
    }
}
