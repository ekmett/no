#pragma once
#include <cuda_runtime.h>
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>

using Word = unsigned long long;
using V = __m256i;
constexpr Word P = 0xffffffff00000001ULL;
constexpr Word EPS = 0xffffffffULL;


static void check(cudaError_t e) {
    if (e != cudaSuccess) {
        std::fprintf(stderr, "CUDA %s\n", cudaGetErrorString(e));
        std::exit(2);
    }
}

__device__ Word sub(Word a, Word b) {
    return a - b - (a < b ? EPS : 0);
}

__device__ Word product(Word y, Word w) {
    const Word hi = __umul64hi(y,w), lo = y*w;
    const Word a = lo + (lo << 32);
    return sub(hi, a - (a >> 32) - Word(a < lo));
}

static V less(V a, V b) {
    V sign = _mm256_set1_epi64x(-9223372036854775807LL - 1);
    return _mm256_cmpgt_epi64(_mm256_xor_si256(b,sign), _mm256_xor_si256(a,sign));
}

static V minus_mod(V a, V b) {
    return _mm256_sub_epi64(_mm256_sub_epi64(a,b), _mm256_srli_epi64(less(a,b),32));
}

static V times_mod(V a, V b) {
    V ah = _mm256_srli_epi64(a,32), bh = _mm256_srli_epi64(b,32);
    V ll = _mm256_mul_epu32(a,b), lh = _mm256_mul_epu32(a,bh);
    V hl = _mm256_mul_epu32(ah,b), hh = _mm256_mul_epu32(ah,bh);
    V mask = _mm256_set1_epi64x(EPS);
    V mid = _mm256_add_epi64(_mm256_srli_epi64(ll,32),
        _mm256_add_epi64(_mm256_and_si256(lh,mask), _mm256_and_si256(hl,mask)));
    V lo = _mm256_blend_epi32(ll, _mm256_slli_epi64(mid,32), 0xaa);
    V hi = _mm256_add_epi64(_mm256_add_epi64(hh,_mm256_srli_epi64(mid,32)),
        _mm256_add_epi64(_mm256_srli_epi64(lh,32), _mm256_srli_epi64(hl,32)));
    V s = _mm256_add_epi64(lo,_mm256_slli_epi64(lo,32));
    V k = _mm256_add_epi64(_mm256_sub_epi64(s,_mm256_srli_epi64(s,32)),less(s,lo));
    return minus_mod(hi,k);
}

template<class F> static double median(int reps, F f) {
    using Clock = std::chrono::steady_clock;
    std::array<double,11> samples{};
    for (auto &s : samples) {
        auto start = Clock::now();
        f(reps);
        s = std::chrono::duration<double,std::micro>(Clock::now()-start).count()/reps;
    }
    std::sort(samples.begin(),samples.end());
    return samples[5];
}
