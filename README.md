# BandIndex

Lean 4 / Mathlib formalization accompanying J. S. Farland, *The band index modulo four: a level-two sum, an alternating
identity, and half-range Jacobsthal sums* (preprint, Zenodo, 2026,
[doi:10.5281/zenodo.24802000](https://doi.org/10.5281/zenodo.24802000)).

Software DOI (all versions): [10.5281/zenodo.24795834](https://doi.org/10.5281/zenodo.24795834); v1.0.0:
[10.5281/zenodo.24795835](https://doi.org/10.5281/zenodo.24795835); v1.0.1:
[10.5281/zenodo.24801915](https://doi.org/10.5281/zenodo.24801915).

For an odd prime `p` let `b(n) = ⌊n²/p⌋` (the band index), `K = (p-1)/2`, `m_j = #{0 < n < p : b(n) ≡ j (mod 4)}`,
`T(p) = ∑_{n=1}^{p-1} i^{b(n)}`, `κ = ∑_{n ≤ (p-1)/4} (n/p)`, `H = ∑_{n ≤ K} (n/p)`, and `hB(p) = -(1/p) ∑_{a<p} a (a/p)`,
the Bernoulli form of the class number from [AlternatingQuadratic](https://github.com/jkfarland-bot/AlternatingQuadratic)
(software [doi:10.5281/zenodo.24795415](https://doi.org/10.5281/zenodo.24795415), preprint
[doi:10.5281/zenodo.24796053](https://doi.org/10.5281/zenodo.24796053)).
For `D = ±1`, `H_D(p) = ∑_{x ≤ K} ((x³ + Dx)/p)` is the half-range Jacobsthal sum.

## What is formalized

- `reflection`: `⌊(m-n)²/m⌋ + 2n = m + ⌊n²/m⌋` for `m > 0` and `0 ≤ n ≤ m`.
- `parity_sum`, `alt_sqrt_sum`: for every odd `m`, `∑_{0<n<m} (-1)^⌊n²/m⌋ = 0` and
  `∑_{j=1}^{m} (-1)^{j+1} ⌊√(jm)⌋ = (m+1)/2` (Chamberland and Dilcher).

For an odd prime `p`, with `K = (p-1)/2`, `b(n) = ⌊n²/p⌋` and `⟨x⟩` the least nonnegative residue of `x` modulo `p`:

- `hsum_eq`, `transfer`: for any character `ψ` of `ZMod p` (with values in any commutative ring), the half sum is
  `ψ(2)` times the quarter sum plus `ψ(-1)ψ(2)` times the rest; for odd `ψ`, `ψ(2) · 2 S_ψ(1/4) = (ψ(2) + 1) S_ψ(1/2)`.
- `half_eq_zero`, `two_kappa`, `half_eq_hB`: `H = 0` for `p ≡ 1 (mod 4)`; `2κ = (1 + (2/p)) H` for `p ≡ 3 (mod 4)`; and
  `H = (2 - (2/p)) hB(p)` for `p ≡ 3 (mod 4)`, `p > 3`.
- `collapse`, `sq_mod_four_mul`: for every odd `p` (not only primes) and every `n`, `b(n) ≡ p (n² - ⟨n²⟩) (mod 4)`; and
  for every `p > 0`, `k² mod 4p = p (b(k) mod 4) + (k² mod p)`.
- `counts_one`, `counts_three`, `counts_sum`, with `m_j` the number of `0 < n < p` with `b(n) ≡ j (mod 4)`:
  `m_0 + m_2 = m_1 + m_3 = K`; for `p ≡ 1 (mod 4)`, `2m_0 = K + 2κ`, `2m_2 = K - 2κ`, `2m_1 = 2m_3 = K`; for
  `p ≡ 3 (mod 4)`, `2m_0 = K + H`, `2m_2 = K - H`, `2m_1 = K + 1`, `2m_3 = K - 1`.
- `T_eq_counts`: `T(p) = (m_0 - m_2) + i (m_1 - m_3)` for every `p`.
- `level_two_one`, `level_two_three`, `T_one`, `T_three`: `T(p) = 2κ` for `p ≡ 1 (mod 4)` and
  `T(p) = (2 - (2/p)) hB(p) + i` for `p ≡ 3 (mod 4)`, `p > 3`.
- `two_kappa_modEq`: `2κ ≡ (p-1)/2 (mod 4)` for `p ≡ 1 (mod 4)`.
- `Hj_one_reduction`, `Hj_neg_one_reduction`: `H_1 = -1 - 2 ∑_{x ∈ 𝒩_{1/2}} ((x²+1)/p)` for every odd prime `p`, and
  `H_{-1} = -2 ∑_{x ∈ 𝒩_{1/2}} ((x²-1)/p)` for `p ≡ 3 (mod 4)`, with `𝒩_{1/2}` the nonresidues below `p/2`.
- `Hj_neg_one_exact`: `H_{-1}(p) = H - K + 8(ν₂ - ν₃)` for `p ≡ 3 (mod 4)`, `p > 3`, with `ν₂`, `ν₃` the numbers of
  consecutive pairs and triples of nonresidues below `p/2`.
- `Hj_neg_one_modEq`, `Hj_mod_four`: for `p ≡ 3 (mod 4)`, `p > 3`, `H_{-1} ≡ (p+3)/2 + (2/p) hB(p) (mod 8)`,
  `H_1 ≡ hB(p) (mod 4)` and `H_{-1} ≡ hB(p) + 1 (mod 4)`.

`BandIndex/Challenge.lean` restates the definitions and the statements; `BandIndex/Solution.lean` imports the proofs in `BandIndex/`.
Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda and con-ron kernels
(`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only.

Not formalized: Dirichlet's class number formula (`hB(p) = h(-p)` for `p ≡ 3 (mod 4)`, `p > 3`, and `2κ = h(-4p)` for
`p ≡ 1 (mod 4)`), which is quoted; the half sum of a general odd character in terms of `B_{1,ξ}`; the spectral form of
`H_D` (Proposition 5.5); the determinant certificates against class number formulas (Theorem 5.6); and the numerical
observations. What the scripts in [`numerics/`](numerics/) test, over finite ranges only:

- Dirichlet's formula in the two forms above, for all primes `5 ≤ p < 3000`, with class numbers counted from reduced
  forms (`bi_check.py`, exact integer arithmetic).
- The spectral form of `H_D` for `D = ±1` at the twelve primes `p ≡ 3 (mod 4)` with `7 ≤ p ≤ 83` (`spectral.py`).
  This is a finite floating-point test: the characters are built from complex exponentials, and the two sides agree
  to within `10⁻⁸`.
- The four determinants of Theorem 5.6, in exact rational arithmetic (`cert.py`).
- The observations of Section 5: the congruences and residue classes of `H_{±1}` for all primes `p ≡ 3 (mod 4)` below
  `6·10⁵` (`hj.c`, integer arithmetic), and the means of `H_{±1}/√p` (`ana.py`, floating point).

The general half-sum formula for odd characters is not checked directly: it enters `spectral.py` only as a term of the
spectral formula.

## Build

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs bubblewrap
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

## AI assistance

The Lean code and the numerical scripts were drafted and repaired by Claude (Anthropic), an AI model, and compiled with
lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland,
chose the questions, directed the work, and is responsible for the contents.

## License

Apache-2.0.
