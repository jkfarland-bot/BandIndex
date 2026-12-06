module

public import Mathlib

@[expose] public section

/-!
# The level-two band sum and half-range Jacobsthal sums (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `BandIndex/Defs.lean` and
states each result with `sorry`; `BandIndex/Solution.lean` proves every statement with the same name and type, using the
development in `BandIndex/`. `AlternatingQuadratic` supplies `hB p = -(1/p) ∑_{a<p} a (a/p)`, the Bernoulli form of the
class number `h(-p)`; its definition is restated below.
-/

open Finset

namespace BandIndex


/-- The number of `n ∈ [1, p - 1]` with `⌊n²/p⌋ ≡ j (mod 4)`. -/
def m (p j : ℕ) : ℕ := ((Icc 1 (p - 1)).filter fun n => n ^ 2 / p % 4 = j).card

/-- The level-two band sum `T(p) = ∑_{n=1}^{p-1} i^{⌊n²/p⌋}`. -/
noncomputable def T (p : ℕ) : ℂ := ∑ n ∈ Icc 1 (p - 1), Complex.I ^ (n ^ 2 / p)

section prime

variable (p : ℕ) [Fact p.Prime]

/-- The Legendre symbol `(n/p)` as an integer. -/
def leg (n : ℕ) : ℤ := quadraticChar (ZMod p) (n : ZMod p)

/-- The quarter sum `κ(p) = ∑_{n=1}^{⌊(p-1)/4⌋} (n/p)`. -/
def kappa : ℤ := ∑ n ∈ Icc 1 ((p - 1) / 4), leg p n

/-- The half sum `H(p) = ∑_{n=1}^{(p-1)/2} (n/p)`. -/
def half : ℤ := ∑ n ∈ Icc 1 ((p - 1) / 2), leg p n

/-- The quarter sum of a character: `∑_{n=1}^{⌊(p-1)/4⌋} ψ(n)`. -/
def qsum {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R) : R := ∑ n ∈ Icc 1 ((p - 1) / 4), ψ n

/-- The half sum of a character: `∑_{n=1}^{(p-1)/2} ψ(n)`. -/
def hsum {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R) : R := ∑ n ∈ Icc 1 ((p - 1) / 2), ψ n

/-- The half-range Jacobsthal sum `H_D(p) = ∑_{x=1}^{(p-1)/2} ((x³ + Dx)/p)`. -/
def Hj (D : ℤ) : ℤ := ∑ x ∈ Icc 1 ((p - 1) / 2), quadraticChar (ZMod p) ((x : ZMod p) ^ 3 + D * x)

/-- `ν₂(p)`: the number of `y ∈ [1, (p-3)/2]` with `y` and `y + 1` both nonresidues. -/
def nu2 : ℕ := ((Icc 1 ((p - 1) / 2 - 1)).filter fun y => leg p y = -1 ∧ leg p (y + 1) = -1).card

/-- `ν₃(p)`: the number of `x ∈ [2, (p-3)/2]` with `x - 1`, `x`, `x + 1` all nonresidues. -/
def nu3 : ℕ :=
  ((Icc 2 ((p - 1) / 2 - 1)).filter fun x => leg p (x - 1) = -1 ∧ leg p x = -1 ∧ leg p (x + 1) = -1).card

end prime

end BandIndex

/-!
## Definitions of the dependency AlternatingQuadratic

Restated verbatim from `AlternatingQuadratic/Defs.lean` (commit b982337), so that this file imports only Mathlib;
Comparator compares them with AlternatingQuadratic's own definitions through the theorems listed in comparator.json
whose statements use them. They come after the definitions above because those, like `BandIndex/Defs.lean`, do not see
the instance `neZero_of_fact_prime`.
-/

namespace AlternatingQuadratic

/-- `NeZero p` from `Fact p.Prime`, named so that every definition summing over `ZMod p` uses this one constant
(see the Palomar template notes, rule 4). -/
instance neZero_of_fact_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- `S(p) = ∑_{z ∈ ZMod p} χ(z) z`, i.e. `∑_{0 ≤ a < p} a (a/p)`. -/
noncomputable def S (p : ℕ) [Fact p.Prime] : ℤ := ∑ z : ZMod p, quadraticChar (ZMod p) z * (z.val : ℤ)

/-- The Bernoulli form of the class number: `hB(p) = -(1/p) ∑_{a<p} a (a/p)`. -/
noncomputable def hB (p : ℕ) [Fact p.Prime] : ℤ := -(S p / p)

end AlternatingQuadratic

namespace BandIndex


/-! ## Any odd modulus -/

theorem reflection {m n : ℕ} (hm : 0 < m) (hn : n ≤ m) : (m - n) ^ 2 / m + 2 * n = m + n ^ 2 / m := by
  sorry

theorem parity_sum {m : ℕ} (hm : m % 2 = 1) : ∑ n ∈ Icc 1 (m - 1), (-1 : ℤ) ^ (n ^ 2 / m) = 0 := by
  sorry

theorem alt_sqrt_sum {m : ℕ} (hm : m % 2 = 1) :
    ∑ j ∈ Icc 1 m, (-1 : ℤ) ^ (j + 1) * (Nat.sqrt (j * m) : ℤ) = ((m + 1) / 2 : ℕ) := by
  sorry

theorem collapse {p : ℕ} (hp : p % 2 = 1) (n : ℕ) :
    ((n ^ 2 / p : ℕ) : ZMod 4) = (p : ZMod 4) * ((n : ZMod 4) ^ 2 - ((n ^ 2 % p : ℕ) : ZMod 4)) := by
  sorry

theorem sq_mod_four_mul (p k : ℕ) (hp : 0 < p) : k ^ 2 % (4 * p) = p * (k ^ 2 / p % 4) + k ^ 2 % p := by
  sorry

theorem T_eq_counts (p : ℕ) :
    T p = (((m p 0 : ℤ) - m p 2 : ℤ) : ℂ) + Complex.I * (((m p 1 : ℤ) - m p 3 : ℤ) : ℂ) := by
  sorry

/-! ## Quarter and half sums -/

theorem hsum_eq {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R) (hp2 : p ≠ 2) :
    hsum p ψ = ψ 2 * qsum p ψ + ψ (-1) * ψ 2 * (hsum p ψ - qsum p ψ) := by
  sorry

theorem transfer {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R) (hp2 : p ≠ 2)
    (hodd : ψ (-1) = -1) : ψ 2 * (2 * qsum p ψ) = (ψ 2 + 1) * hsum p ψ := by
  sorry

theorem half_eq_zero {p : ℕ} [hp : Fact p.Prime] (h1 : p % 4 = 1) : half p = 0 := by
  sorry

theorem two_kappa {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) :
    2 * kappa p = (1 + quadraticChar (ZMod p) 2) * half p := by
  sorry

theorem half_eq_hB {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3) :
    half p = (2 - quadraticChar (ZMod p) 2) * AlternatingQuadratic.hB p := by
  sorry

/-! ## The level-two theorem -/

theorem counts_one {p : ℕ} [hp : Fact p.Prime] (h1 : p % 4 = 1) :
    2 * (m p 0 : ℤ) = ((p - 1) / 2 : ℕ) + 2 * kappa p ∧ 2 * (m p 2 : ℤ) = ((p - 1) / 2 : ℕ) - 2 * kappa p ∧
    2 * (m p 1 : ℤ) = ((p - 1) / 2 : ℕ) ∧ 2 * (m p 3 : ℤ) = ((p - 1) / 2 : ℕ) := by
  sorry

theorem counts_three {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) :
    2 * (m p 0 : ℤ) = ((p - 1) / 2 : ℕ) + half p ∧ 2 * (m p 2 : ℤ) = ((p - 1) / 2 : ℕ) - half p ∧
    2 * (m p 1 : ℤ) = ((p - 1) / 2 : ℕ) + 1 ∧ 2 * (m p 3 : ℤ) = ((p - 1) / 2 : ℕ) - 1 := by
  sorry

theorem counts_sum {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    m p 0 + m p 2 = (p - 1) / 2 ∧ m p 1 + m p 3 = (p - 1) / 2 := by
  sorry

theorem level_two_one {p : ℕ} [hp : Fact p.Prime] (h1 : p % 4 = 1) :
    (m p 0 : ℤ) - m p 2 = 2 * kappa p ∧ m p 1 = m p 3 := by
  sorry

theorem level_two_three {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3) :
    (m p 0 : ℤ) - m p 2 = (2 - quadraticChar (ZMod p) 2) * AlternatingQuadratic.hB p ∧ (m p 1 : ℤ) - m p 3 = 1 := by
  sorry

theorem T_one {p : ℕ} [hp : Fact p.Prime] (h1 : p % 4 = 1) : T p = 2 * (kappa p : ℂ) := by
  sorry

theorem T_three {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3) :
    T p = ((2 - quadraticChar (ZMod p) 2) * AlternatingQuadratic.hB p : ℤ) + Complex.I := by
  sorry

theorem two_kappa_modEq {p : ℕ} [hp : Fact p.Prime] (h1 : p % 4 = 1) :
    2 * kappa p ≡ ((p - 1) / 2 : ℕ) [ZMOD 4] := by
  sorry

/-! ## Half-range Jacobsthal sums -/

theorem Hj_one_reduction {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Hj p 1 = -1 - 2 * ∑ x ∈ (Icc 1 ((p - 1) / 2)).filter (fun x => leg p x = -1),
      quadraticChar (ZMod p) ((x : ZMod p) ^ 2 + 1) := by
  sorry

theorem Hj_neg_one_reduction {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) :
    Hj p (-1) = -2 * ∑ x ∈ (Icc 1 ((p - 1) / 2)).filter (fun x => leg p x = -1),
      quadraticChar (ZMod p) ((x : ZMod p) ^ 2 - 1) := by
  sorry

theorem Hj_neg_one_exact {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Hj p (-1) = half p - ((p - 1) / 2 : ℕ) + 8 * ((nu2 p : ℤ) - nu3 p) := by
  sorry

theorem Hj_neg_one_modEq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Hj p (-1) ≡ ((p + 3) / 2 : ℕ) + quadraticChar (ZMod p) 2 * AlternatingQuadratic.hB p [ZMOD 8] := by
  sorry

theorem Hj_mod_four {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Hj p 1 ≡ AlternatingQuadratic.hB p [ZMOD 4] ∧ Hj p (-1) ≡ AlternatingQuadratic.hB p + 1 [ZMOD 4] := by
  sorry

end BandIndex
