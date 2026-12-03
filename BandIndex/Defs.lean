module

public import Mathlib

@[expose] public section

/-!
# Definitions

For a positive integer `p` and `n ≥ 1`, the *band index* of `n` is `b(n) = ⌊n²/p⌋`.

* `m p j` counts the `n` in `[1, p - 1]` with `b(n) ≡ j (mod 4)`.
* `T p = ∑_{n=1}^{p-1} i^{b(n)}`, the level-two band sum.
* `leg p n = (n/p)`, the Legendre symbol as an integer.
* `kappa p = ∑_{n ≤ (p-1)/4} (n/p)` and `half p = ∑_{n ≤ (p-1)/2} (n/p)`, the quarter and half sums.
* `qsum ψ`, `hsum ψ`: the quarter and half sums of a multiplicative character `ψ` of `ZMod p`.
* `Hj p D = ∑_{x ≤ (p-1)/2} ((x³ + Dx)/p)`, the half-range Jacobsthal sum.
* `nu2 p`, `nu3 p`: the numbers of pairs and triples of consecutive nonresidues below `p/2`.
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
