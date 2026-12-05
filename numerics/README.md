# Numerical checks

These scripts check statements of the note independently of the Lean development, over finite ranges; they are not
proofs. `bi_check.py`, `hj.c` and `pairs.c` use exact integer arithmetic and `cert.py` exact rational arithmetic.
`spectral.py` is a finite floating-point test: it builds the characters from complex exponentials and accepts when the
two sides of Proposition 5.5 agree to within `10⁻⁸`. The means printed by `ana.py` are computed in floating point.

- `bi_check.py` (Python 3, standard library). Output: `bi_check_out.txt`.
  1. Reflection, the parity sum and `∑_{j=1}^m (-1)^{j+1} ⌊√(jm)⌋ = (m+1)/2`, all odd `m < 2000`.
  2. The collapse, `k² mod 4p = p (b(k) mod 4) + (k² mod p)`, the counts `m_j`, `T(p)`, `H = 0` or
     `H = (2 - (2/p)) hB(p)`, `2κ = (1 + (2/p)) H`, `2κ ≡ (p-1)/2 (mod 4)`, all primes `5 ≤ p < 10^4`.
  3. For `p ≡ 3 (mod 4)` in the same range: the reductions of `H_{±1}` to nonresidues, the exact formula for `H_{-1}`,
     and the congruences modulo 8 and 4.
  4. The classical identifications `hB(p) = h(-p)` (`p ≡ 3 mod 4`) and `2κ = h(-4p)` (`p ≡ 1 mod 4`), all primes
     `5 ≤ p < 3000`, with class numbers counted from reduced forms (not formalized).
- `hj.c` (C). `./hj 7 600000 > hj_all.txt` prints `p, H_1(p), H_{-1}(p), H/(2 - (2/p))` for all primes `p ≡ 3 (mod 4)` in
  `[7, 6·10^5)`; the last column is `hB(p) = h(-p)`.
- `ana.py` (Python 3, numpy) reads `hj_all.txt`: the congruences, the residues modulo 16, the absence of a mod 8 law for
  `H_1`, and the means (Observation 5.8).
- `cert.py` (Python 3, standard library): the four determinants of Theorem 5.6, class numbers from reduced forms.
- `spectral.py` (Python 3, numpy, imports `cert.py`): Proposition 5.5 for `D = ±1` at the twelve primes `7 ≤ p ≤ 83`,
  `p ≡ 3 (mod 4)`, with every character built explicitly from complex exponentials; the two sides are compared in
  floating point with tolerance `10⁻⁸`. Also class number spot checks. The half-sum formula
  `S_ξ(1/2) = (conj ξ(2) - 2) B_{1,ξ}` enters only as a term of the right-hand side; it is not checked on its own.
- `pairs.c` (C): the identities in the proof of Theorem 5.3 for all primes `p ≡ 3 (mod 4)` in `[7, 10^6)`
  (`./pairs 7 300000`, and so on in ranges).

Output of `ana.py`, `cert.py` and `spectral.py`: `b5_out.txt`; output of `pairs.c` over `[7, 10^6)` in four ranges: `pairs_out.txt`. Result: 0 mismatches.

```
python3 bi_check.py > bi_check_out.txt
gcc -O2 -o hj hj.c && ./hj 7 600000 > hj_all.txt
(python3 ana.py; python3 cert.py; python3 spectral.py) > b5_out.txt
```
