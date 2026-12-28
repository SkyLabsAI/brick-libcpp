/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */
#include <cstddef>
#include <cstdint>
#include <immintrin.h>

__attribute__((target("avx2")))
inline __m256i eq_bytes(__m256i const a, __m256i const b) {
    return _mm256_cmpeq_epi8(a, b);
}

__attribute__((target("avx2")))
uint32_t match_byte_mask_32(uint8_t const *const buf, uint8_t const needle) {
    __m256i const v =
        _mm256_loadu_si256(reinterpret_cast<__m256i_u const *>(buf));
    __m256i const target = _mm256_set1_epi8(static_cast<char>(needle));
    __m256i const matches = eq_bytes(v, target);
    return static_cast<uint32_t>(_mm256_movemask_epi8(matches));
}

__attribute__((target("avx2")))
inline __m256i range_0x60_0x7f_bytes(__m256i const v) {
    __m256i const biased =
        _mm256_sub_epi8(v, _mm256_set1_epi8(static_cast<char>(0xe0)));
    __m256i const upper = _mm256_set1_epi8(static_cast<char>(0xa0));
    return _mm256_cmpgt_epi8(upper, biased);
}

__attribute__((target("avx2")))
uint32_t control_mask_32(uint8_t const *const buf) {
    __m256i const v =
        _mm256_loadu_si256(reinterpret_cast<__m256i_u const *>(buf));
    __m256i const jd = eq_bytes(v, _mm256_set1_epi8(static_cast<char>(0x5b)));
    __m256i const push = range_0x60_0x7f_bytes(v);
    __m256i const ctrl = _mm256_or_si256(jd, push);
    return static_cast<uint32_t>(_mm256_movemask_epi8(ctrl));
}

__attribute__((target("avx2")))
void scan_control_masks(
    uint8_t const *const code,
    size_t const nblocks,
    uint32_t *const out_masks) {
    size_t b = 0;
    while (b < nblocks) {
        out_masks[b] = control_mask_32(code + size_t{32} * b);
        b = b + 1;
    }
}

__attribute__((target("avx2")))
__m128i extract_hi_128(__m256i const v) {
    return _mm256_extracti128_si256(v, 1);
}

__attribute__((target("avx2")))
__m256i bswap_256(__m256i v) {
    v = _mm256_permute4x64_epi64(v, 27);
    return _mm256_shuffle_epi8(
        v,
        _mm256_setr_epi64x(
            0x0001020304050607LL,
            0x08090a0b0c0d0e0fLL,
            0x0001020304050607LL,
            0x08090a0b0c0d0e0fLL));
}

__attribute__((target("avx2")))
void store_256(uint8_t *const out, __m256i const v) {
    _mm256_storeu_si256(reinterpret_cast<__m256i_u *>(out), v);
}

__attribute__((target("avx2")))
__m256i andnot_256(__m256i const a, __m256i const b) {
    return _mm256_andnot_si256(a, b);
}

__attribute__((target("avx2")))
uint32_t movemask_32(__m256i const v) {
    return static_cast<uint32_t>(_mm256_movemask_epi8(v));
}

__attribute__((target("avx2")))
__m256i shuffle_halves_256(__m256i const a, __m256i const mask) {
    return _mm256_shuffle_epi8(a, mask);
}
