_Independent review by Claude Sonnet (Anthropic), 3 December 2026, of Challenge.lean against the companion note. Written before the changes it prompted; the review notes in formalization.yaml say what was changed in response._

# Review of BandIndex: Challenge.lean against paper/band_index.tex and formalization.yaml

Scope: statements only, not proofs. Lean was not available in the review environment, so elaboration was read by hand. As an extra check I transcribed the Challenge statements into Python with Lean's conventions (natural floor division, Int division in hB, quadraticChar value 0 at 0). I ran them for every prime p < 1500, plus small ranges of odd m, k and n for the elementary lemmas. Every statement held, with no counterexample.

## Results table

| Note result | Challenge theorem(s) | Verdict | Comment |
|---|---|---|---|
| Lemma 2.1 (reflection) | `reflection` | MATCH WITH A HARMLESS DIFFERENCE | The floor statement matches: `(m-n)^2/m + 2*n = m + n^2/m` with `0<m`, `n ≤ m`, so `m-n` does not truncate. The note's last sentence ("the same holds with the ceiling") has no Challenge statement. The ceiling version is used in the note's proof of Thm 2.3 (it is inside the development, not in Challenge). |
| Cor 2.2 (parity sum) | `parity_sum` | MATCH | `m%2=1`, sum over `Icc 1 (m-1)` of `(-1:ℤ)^(n^2/m)` is 0. |
| Thm 2.3 (Chamberland-Dilcher) | `alt_sqrt_sum` | MATCH | `Nat.sqrt (j*m)` is floor(sqrt(jm)), sum over `Icc 1 m`, sign `(-1)^(j+1)`, right side `((m+1)/2 : ℕ)`, which is exact division for odd m. |
| Prop 3.2 | `hsum_eq` | MATCH | Any `MulChar (ZMod p) R`, R a commutative ring, `p ≠ 2`, prime. The formula is identical. The sums run over [1,K] and [1,⌊(p-1)/4⌋], where every argument is a unit. |
| Cor 3.3(1) transfer | `transfer` | MATCH WITH A HARMLESS DIFFERENCE | Matches `ψ(2)·2 S(1/4) = (ψ(2)+1) S(1/2)` for odd ψ. The note's rewriting for `|ψ(2)|=1` (conjugate form) is not stated; it is a remark, not part of the claim. |
| Cor 3.3(2) | `half_eq_zero` | MATCH | `p%4=1` gives `half p = 0`. |
| Cor 3.3(3) | `two_kappa` | MATCH | `p%4=3`, `2*kappa p = (1+χ(2))*half p`. |
| Prop 3.4 | `half_eq_hB` | MATCH | Requires `3<p`, `p%4=3`, as in the note. `H = (2-χ(2)) hB`. The integer division in hB is exact here (see definitions). |
| Lemma 4.1 (collapse) | `collapse` | MATCH WITH A HARMLESS DIFFERENCE | The Lean statement is `b(n) ≡ p(n² - ⟨n²⟩)` in `ZMod 4` for odd p. This is the first half of the lemma. The second half, `n² ≡ (n mod 2) (mod 4)`, is not stated. It is a standard fact, and the Lean form uses `(n:ZMod 4)^2`, which is the same quantity. |
| Thm 4.3, p≡1 (4) | `counts_one` | MATCH | The statements are the note's counts multiplied by 2 (`2 m0 = K+2κ`, `2 m2 = K-2κ`, `2 m1 = 2 m3 = K`). The casts are `ℕ→ℤ` on the whole `((p-1)/2 : ℕ)`, so the subtraction `K-2κ` is in ℤ. |
| Thm 4.3, p≡3 (4) | `counts_three` | MATCH | `2 m0 = K+H`, `2 m2 = K-H`, `2 m1 = K+1`, `2 m3 = K-1`. The subtraction is in ℤ (the ascription `((p-1)/2 : ℕ)` is coerced as a unit), so there is no truncation at p=3. |
| Thm 4.4, p≡1 (4) | `level_two_one`, `T_one` | MATCH | `m0-m2 = 2κ` (in ℤ), `m1 = m3`, `T p = 2κ` in ℂ. The identification `2κ = h(-4p)` is quoted and not formalized, as the note and yaml say. |
| Thm 4.4, p≡3 (4), p>3 | `level_two_three`, `T_three` | MATCH | `3<p`, `m0-m2 = (2-χ(2)) hB`, `m1-m3 = 1`, `T = ((2-χ(2)) hB : ℤ) + I`. |
| display `T = (m0-m2)+i(m1-m3)` (intro) | `T_eq_counts` | MATCH | Stated for all `p : ℕ` (more general, and true since `i^b` depends only on b mod 4). The yaml labels it "Theorem 4.4: T in terms of the counts", but it is the displayed identity in the Introduction. This is only a labelling nit. |
| Cor 4.5 | `counts_sum`, `two_kappa_modEq` | MATCH | `m0+m2 = m1+m3 = (p-1)/2` for `p≠2`. `2κ ≡ (p-1)/2 [ZMOD 4]` for `p%4=1`. The restatement "h(-4p) ≡ (p-1)/2" is quoted. |
| Remark 4.6, identity for ⟨k²⟩_{4p} | `sq_mod_four_mul` | MATCH | `k^2 % (4p) = p*(k^2/p % 4) + k^2 % p` for `0<p`, all k. The deduction of CD's Lemma 5.5 is not formalized, as stated. |
| Prop 5.2 (D=1) | `Hj_one_reduction` | MATCH WITH A HARMLESS DIFFERENCE | `H_1 = -1 - 2 Σ_{x∈N_{1/2}} χ(x²+1)` with `N_{1/2}` as the filter of [1,K] by `leg x = -1`. Only `p≠2` is assumed (weaker than the section's standing p≡3 (4)), so the claim is stronger. The general-D identity `2H_D = -1-(D/p)-4Σ` is not stated, only the D=±1 specialisations. |
| Prop 5.2 (D=-1) | `Hj_neg_one_reduction` | MATCH | `p%4=3`, `H_{-1} = -2 Σ χ(x²-1)` over nonresidues in [1,K]. |
| Thm 5.3 | `Hj_neg_one_exact` | MATCH | `3<p`, `p%4=3`. `Hj p (-1) = half p - K + 8(ν2-ν3)`. `nu2` uses `Icc 1 (K-1)`, `nu3` uses `Icc 2 (K-1)`, as in the note. All subtractions are in ℤ, or `x-1` with `x ≥ 2`. |
| Cor 5.4 mod 8 | `Hj_neg_one_modEq` | MATCH | `H_{-1} ≡ ((p+3)/2 : ℕ) + χ(2) hB [ZMOD 8]`. `(p+3)/2` is exact, since p is odd. |
| Cor 5.4 mod 4 | `Hj_mod_four` | MATCH | `H_1 ≡ hB`, `H_{-1} ≡ hB+1 [ZMOD 4]`. The conjunction is faithful. The remark `hB = h(-p)` is quoted. |

## Definitions checked

- `m p j`: filter of `Icc 1 (p-1)` by `n^2/p % 4 = j`. MATCH, with `b(n) = ⌊n²/p⌋` as natural floor.
- `T p`: `Σ_{n=1}^{p-1} I^(n^2/p)`. MATCH. It is defined for all p, and the note's p is an odd prime, so this is a harmless generalisation.
- `leg p n`: `quadraticChar (ZMod p) n` as ℤ. MATCH. It is the Legendre symbol, with value 0 at multiples of p. This is never used at 0 in a sum (sums start at 1 and stay below p).
- `kappa`: `Σ_{1}^{⌊(p-1)/4⌋} leg`. MATCH. The ℕ-division floor is correct.
- `half`: `Σ_{1}^{(p-1)/2} leg`. MATCH.
- `qsum`, `hsum`: character sums over the same ranges, `MulChar (ZMod p) R`. MATCH.
- `Hj D`: `Σ_{x=1}^{(p-1)/2} χ(x³ + D x)` with D cast from ℤ into `ZMod p`. MATCH.
- `nu2`: `y ∈ [1, K-1]`, `leg y = leg (y+1) = -1`. MATCH. The ℕ-subtraction `(p-1)/2 - 1` is harmless for p ≥ 3.
- `nu3`: `x ∈ [2, K-1]`, `leg(x-1) = leg x = leg(x+1) = -1`. MATCH. `x-1` is a natural subtraction with `x ≥ 2`, so there is no truncation.
- `AlternatingQuadratic.S`: `Σ_{z:ZMod p} χ(z) z.val`. MATCH. The `a=0` term is 0.
- `AlternatingQuadratic.hB`: `-(S p / p)` with integer division. MATCH WITH A HARMLESS DIFFERENCE. The note defines `h_B(p) = -(1/p) Σ a (a/p)` over ℚ. Int division agrees when `p ∣ S`. That holds for `p ≡ 3 (4)`, p > 3 (S = -p·h) and for `p ≡ 1 (4)` (S = 0). It fails only at p = 3, where the Lean value is 1 against the note's 1/3. Every Challenge theorem using `hB` assumes `3<p` and `p%4=3`, so the discrepancy never enters. Numerical check: `S/p` is exact for all those p < 1500.

## Other checks

- Challenge theorems with no note counterpart: none (`T_eq_counts` is the Introduction display, `sq_mod_four_mul` is Remark 4.6).
- Results the yaml lists as formalized with no Challenge theorem: none. Lemmas 3.1, 4.2 and 5.1 are declared "inside the development", which is accurate.
- Yaml and note overstatements, all minor:
  1. The note's Introduction sentence "Every result of Sections 2-5 except ... is formalized" is weaker than Section 6 and the yaml. It omits the half sum of a general odd character in terms of `B_{1,ξ}`, which is not formalized (the Section 6 and yaml notes do say so). It also omits the ceiling clause of Lemma 2.1, the second clause of Lemma 4.1, and the general-D clause of Prop 5.2.
  2. The yaml `project.description` says "2 kappa = (p-1)/2 (mod 4)" without "p = 1 (mod 4)". The Lean theorem has the hypothesis and the alignment list is correct.
  3. The yaml cites "Theorem 4.4: T in terms of the counts" for `T_eq_counts`. The identity is the Introduction display, not part of Theorem 4.4.
- No hypothesis in a Challenge theorem is stronger than the note's, apart from `3<p` where the note also requires `p>3`. Several theorems are stated more generally than the note (all p for `T_eq_counts`, `p≠2` for `Hj_one_reduction`).

## Discrepancies

Count: 0 (several harmless partial-coverage differences, listed above).

SIGN-OFF: APPROVED WITH NOTES, all Challenge statements match the note with no real discrepancy, and the notes are minor partial-coverage items (the ceiling clause of Lemma 2.1, the second clause of Lemma 4.1, the general-D clause of Prop 5.2, the integer-division hB being exact only for p>3, p≡3 mod 4).
