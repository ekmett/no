// Gold padded helper extension. Reuse the Montgomery operations of lde.cu.
// One device launch per stage across the 8 or 27 columns, four cosets interleaved.
#include "goldilocks.cuh"
#include <cstring>

constexpr int max_columns = 27;
constexpr int threads = 256;

// Decimation in frequency leaves coefficient k at bit_reverse(k).
__global__ void interpolate(int columns, int n, int h, const Word *inverse, Word *values) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= columns * n / 2) return;
    int a = i + (i / h) * h;
    Word x = values[a], y = values[a+h];
    values[a] = sub(x, P-y);
    values[a+h] = product(sub(x,y), inverse[(i % h) * (n / (2*h))]);
}

// Domain's factors already contain 1/n and use bit-reversed row indices.
__global__ void spread(int columns, int n, const Word *in, const Word *powers, Word *out) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < columns * 4 * n) out[i] = product(in[i/4], powers[i % (4*n)]);
}

__global__ void evaluate(int columns, int n, int h, const Word *forward, Word *values) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= columns * 2 * n) return;
    int a = i + (i / (4*h)) * (4*h);
    int b = a + 4*h;
    Word x = values[a];
    Word y = product(values[b], forward[(i/4 % h) * (n / (2*h))]);
    values[a] = sub(x, P-y);
    values[b] = sub(x,y);
}

struct Workspace {
    int n;
    Word *host, *device;
    cudaEvent_t events[4];
};

extern "C" void helpers_start() {
    check(cudaSetDevice(0));
    check(cudaFree(nullptr));
}

// The standalone benchmark exits on any CUDA error. It never retries on CPU.
extern "C" Workspace *helpers_new(int n, const Word *tables) {
    auto w = new Workspace{n};
    size_t batch = max_columns * n * sizeof(Word);
    check(cudaMallocHost(&w->host, 5 * batch));
    check(cudaMalloc(&w->device, 5 * batch + 5 * n * sizeof(Word)));
    for (auto &event : w->events) check(cudaEventCreate(&event));
    check(cudaMemcpy(w->device, tables, 5*n*sizeof(Word), cudaMemcpyHostToDevice));
    check(cudaDeviceSynchronize());
    return w;
}

extern "C" void helpers_free(Workspace *w) {
    for (auto event : w->events) check(cudaEventDestroy(event));
    check(cudaFree(w->device));
    check(cudaFreeHost(w->host));
    delete w;
}

extern "C" void helpers_run(Workspace *w, int columns, const Word *input, Word *output, float *ms) {
    if (columns != 8 && columns != max_columns) {
        std::fprintf(stderr, "invalid helper batch width\n");
        std::exit(2);
    }
    int n = w->n;
    const Word *inverse = w->device, *forward = inverse + n/2, *powers = forward + n/2;
    Word *in = w->device + 5*n, *out = in + columns*n;
    size_t bytes = columns * n * sizeof(Word);
    auto e = w->events;
    auto blocks = [](int count) { return (count + threads - 1)/threads; };
    std::memcpy(w->host, input, bytes);
    check(cudaEventRecord(e[0]));
    check(cudaMemcpyAsync(in, w->host, bytes, cudaMemcpyHostToDevice));
    check(cudaEventRecord(e[1]));
    for (int h = n/2; h; h /= 2)
        interpolate<<<blocks(columns*n/2), threads>>>(columns, n, h, inverse, in);
    spread<<<blocks(columns*4*n), threads>>>(columns, n, in, powers, out);
    for (int h = 1; h < n; h *= 2)
        evaluate<<<blocks(columns*2*n), threads>>>(columns, n, h, forward, out);
    check(cudaGetLastError());
    check(cudaEventRecord(e[2]));
    check(cudaMemcpyAsync(w->host + columns*n, out, 4*bytes, cudaMemcpyDeviceToHost));
    check(cudaEventRecord(e[3]));
    check(cudaEventSynchronize(e[3]));
    for (int i = 0; i < 3; ++i) check(cudaEventElapsedTime(ms+i, e[i], e[i+1]));
    std::memcpy(output, w->host + columns*n, 4*bytes);
}
