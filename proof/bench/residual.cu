// Five-column low-degree extension for the late prime q = k * 2^128 + 1.
// All field values, including twiddles, use Montgomery radix 2^256.
#include <cuda_runtime.h>
#include <memory>

using Word = unsigned long long;
using Wide = unsigned __int128;
struct Element { Word x[4]; };
struct Domain { Element q, one, inverse, root, shift, scale; };
static_assert(sizeof(Domain) == 6 * 32);
struct Parameters {
    Element point, reciprocal, vanishing[4], factors[4][5], slopes[5], bias;
};
static_assert(sizeof(Parameters) == 32 * 32);

__device__ Element plus(Element a, Element b) {
    Word carry = 0;
    #pragma unroll
    for (int i = 0; i < 4; ++i) {
        Wide sum = Wide(a.x[i]) + b.x[i] + carry;
        a.x[i] = Word(sum);
        carry = sum >> 64;
    }
    return a;
}

__device__ Element minus(Element a, Element b, Element q) {
    Word borrow = 0;
    #pragma unroll
    for (int i = 0; i < 4; ++i) {
        Wide diff = Wide(a.x[i]) - b.x[i] - borrow;
        a.x[i] = Word(diff);
        borrow = diff >> 127;
    }
    return borrow ? plus(a, q) : a;
}

__device__ Element reduce(Element x, Element q) {
    // x < 2q. A borrow restores x.
    return minus(x, q, q);
}

__device__ Element mul(Element a, Element b, Element q) {
    // At each step t <- (t + a[i] b + m q) / 2^64. Since t < 2q,
    // the new t < 2q as well, hence the top carry sum fits a word.
    Element t{};
    #pragma unroll
    for (int i = 0; i < 4; ++i) {
        Word carry = 0;
        #pragma unroll
        for (int j = 0; j < 4; ++j) {
            Wide z = Wide(a.x[i]) * b.x[j] + t.x[j] + carry;
            t.x[j] = Word(z);
            carry = z >> 64;
        }
        Word hi = carry;
        Word m = -t.x[0];  // q[0] = 1
        carry = m != 0;
        #pragma unroll
        for (int j = 1; j < 4; ++j) {
            Wide z = Wide(m) * q.x[j] + t.x[j] + carry;
            t.x[j - 1] = Word(z);
            carry = z >> 64;
        }
        t.x[3] = hi + carry;
    }
    return reduce(t, q);
}

__device__ Element power(Element acc, Element base, int i, Element q) {
    while (i) {
        if (i & 1) acc = mul(acc, base, q);
        base = mul(base, base, q);
        i >>= 1;
    }
    return acc;
}

// Rebuild per proof because the field and domain follow the integer root.
__global__ void factors(Domain d, int n, Element *forward, Element *inverse, Element *scale) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < 2*n) forward[i] = power(d.one, d.root, i, d.q);
    if (i < n/2) inverse[i] = power(d.one, d.inverse, i, d.q);
    if (i < n) scale[i] = power(d.scale, d.shift, i, d.q);
}

// First bit-reverse the original columns. Before the forward transform,
// incorporate the inverse normalization, coset shift and zero padding.
__global__ void scatter(Element q, int n, const Element *in, Element *out, const Element *scale) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    int size = scale ? 4*n : n;
    if (i >= 5*size) return;
    int col = i/size;
    int k = __brev(unsigned(i % size)) >> (32 - (__ffs(size) - 1));
    Element x{};
    if (k < n) {
        x = in[col*n + k];
        if (scale) x = mul(x, scale[k], q);
    }
    out[i] = x;
}

__global__ void butterfly(Element q, int size, int h, const Element *tw, Element *a) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= 5*size/2) return;
    int j = i + (i/h)*h;
    Element x = a[j];
    Element y = mul(a[j + h], tw[(i % h) * (size/(2*h))], q);
    a[j] = reduce(plus(x, y), q);
    a[j + h] = minus(x, y, q);
}

// The first half of the root powers is already in the FFT workspace.
// Index 1 receives the reciprocal of the product of all denominators.
__global__ void denominators(Element q, Element shift, Element point, Element reciprocal,
                             const Element *fw, int size, Element *tree) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= size) return;
    if (i == 0) tree[1] = reciprocal;
    Element t = mul(shift, fw[i % (size/2)], q);
    if (i >= size/2) t = minus({}, t, q);
    tree[size+i] = minus(t, point, q);
}

// Prefix-independent batch division. A level boundary is a launch
// boundary. On descent, (ab)⁻¹ b and (ab)⁻¹ a replace a and b together.
template<bool divide>
__global__ void level(Element q, int count, Element *tree) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= count) return;
    int j = count + i;
    Element a = tree[2*j], b = tree[2*j+1];
    if (divide) {
        Element inv = tree[j];
        tree[2*j] = mul(inv, b, q);
        tree[2*j+1] = mul(inv, a, q);
    } else {
        tree[j] = mul(a, b, q);
    }
}

__global__ void blend(Element q, int size, const Element *cols, const Parameters p,
                      Element *tree) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= size) return;
    int r = i % 4;
    Element x = cols[i], y = cols[size+i], z = cols[2*size+i];
    Element s = mul(cols[3*size+i], minus(reduce(plus(x,y),q), z,q), q);
    Element m = mul(cols[4*size+i], minus(mul(x,y,q), z,q), q);
    Element v = mul(reduce(plus(s,m),q), p.vanishing[r], q);
    Element t = p.bias;
    #pragma unroll
    for (int j = 0; j < 5; ++j) {
        Element a = cols[j*size+i];
        v = reduce(plus(v, mul(p.factors[r][j], a, q)), q);
        t = reduce(plus(t, mul(p.slopes[j], a, q)), q);
    }
    tree[i] = reduce(plus(v, mul(t, tree[size+i], q)), q);
}

struct Workspace {
    Element *data = nullptr;
    int n = 0;
    Domain domain{};
    cudaEvent_t event[5]{};
    ~Workspace() {
        for (auto e : event) if (e) cudaEventDestroy(e);
        if (data) cudaFree(data);
    }
};

#define CHECK(expr) do { auto err = (expr); if (err != cudaSuccess) return cudaGetErrorString(err); } while (0)

extern "C" const char *residual_new(int max_n, Workspace **out, size_t *bytes) {
    auto w = std::make_unique<Workspace>();
    *bytes = 34 * max_n * sizeof(Element);
    CHECK(cudaMalloc(&w->data, *bytes));
    for (auto &e : w->event) CHECK(cudaEventCreate(&e));
    *out = w.release();
    return nullptr;
}

extern "C" void residual_free(Workspace *w) {
    delete w;
}

extern "C" const char *residual_run(Workspace *w, int n, const Domain *d,
                                    const Element *host, Element *out, float *ms) {
    w->n = 0;
    Element *in = w->data, *tmp = in + 5*n, *dst = tmp + 5*n;
    Element *fw = dst + 20*n, *inv = fw + 2*n, *scale = inv + n/2;
    auto e = w->event;
    constexpr int block = 128;
    auto blocks = [](int count) { return (count + block - 1)/block; };
    CHECK(cudaEventRecord(e[0]));
    CHECK(cudaMemcpy(in, host, 5*n*sizeof(Element), cudaMemcpyHostToDevice));
    CHECK(cudaEventRecord(e[1]));
    factors<<<blocks(2*n), block>>>(*d, n, fw, inv, scale);
    CHECK(cudaEventRecord(e[2]));
    scatter<<<blocks(5*n), block>>>(d->q, n, in, tmp, nullptr);
    for (int h = 1; h < n; h *= 2)
        butterfly<<<blocks(5*n/2), block>>>(d->q, n, h, inv, tmp);
    scatter<<<blocks(20*n), block>>>(d->q, n, tmp, dst, scale);
    for (int h = 1; h < 4*n; h *= 2)
        butterfly<<<blocks(10*n), block>>>(d->q, 4*n, h, fw, dst);
    CHECK(cudaGetLastError());
    CHECK(cudaEventRecord(e[3]));
    CHECK(cudaMemcpy(out, dst, 20*n*sizeof(Element), cudaMemcpyDeviceToHost));
    CHECK(cudaEventRecord(e[4]));
    CHECK(cudaEventSynchronize(e[4]));
    for (int i = 0; i < 4; ++i) CHECK(cudaEventElapsedTime(ms+i, e[i], e[i+1]));
    w->domain = *d;
    w->n = n;
    return nullptr;
}

extern "C" const char *residual_blend(Workspace *w, int size, const Parameters *p,
                                      Element *out, float *ms) {
    if (!w->n || size != 4*w->n) return "missing resident extension";
    // Reuse the first 8n of the 10n input and scratch words. The
    // upper level nodes are dead by the time the output replaces them.
    Element *tree = w->data, *cols = tree + 10*w->n, *fw = cols + 5*size;
    w->n = 0;
    auto e = w->event;
    auto q = w->domain.q;
    constexpr int block = 128;
    auto blocks = [](int count) { return (count + block - 1)/block; };
    CHECK(cudaEventRecord(e[0]));
    denominators<<<blocks(size), block>>>(q, w->domain.shift, p->point, p->reciprocal, fw, size, tree);
    for (int h = size/2; h >= 2; h /= 2)
        level<false><<<blocks(h), block>>>(q, h, tree);
    for (int h = 1; h < size; h *= 2)
        level<true><<<blocks(h), block>>>(q, h, tree);
    CHECK(cudaEventRecord(e[1]));
    blend<<<blocks(size), block>>>(q, size, cols, *p, tree);
    CHECK(cudaGetLastError());
    CHECK(cudaEventRecord(e[2]));
    CHECK(cudaMemcpy(out, tree, size*sizeof(Element), cudaMemcpyDeviceToHost));
    CHECK(cudaEventRecord(e[3]));
    CHECK(cudaEventSynchronize(e[3]));
    for (int i = 0; i < 3; ++i) CHECK(cudaEventElapsedTime(ms+i, e[i], e[i+1]));
    return nullptr;
}
