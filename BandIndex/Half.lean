module

public import BandIndex.Elementary
public import AlternatingQuadratic.Core
public import AlternatingQuadratic.Prime

public section

/-! # Splitting `[1, p - 1]`, the quarter and half sums, and the Bernoulli form of `H` -/

open Finset

namespace BandIndex

/-! ## Splitting lemmas (any odd `p`) -/

section split

variable {M : Type*} [AddCommMonoid M]

/-- `∑_{a=1}^{p-1} f(a) = ∑_{t=1}^{(p-1)/2} (f(t) + f(p - t))` for odd `p`. -/
lemma split_refl {p : ℕ} (hp : p % 2 = 1) (f : ℕ → M) :
    ∑ a ∈ Icc 1 (p - 1), f a = ∑ t ∈ Icc 1 ((p - 1) / 2), (f t + f (p - t)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (Icc 1 (p - 1)) (fun a => a ≤ (p - 1) / 2)]
  congr 1
  · congr 1; ext a; simp only [mem_filter, mem_Icc]; omega
  · refine sum_nbij' (fun a => p - a) (fun t => p - t) ?_ ?_ ?_ ?_ ?_ <;>
      intro a ha <;> simp only [mem_filter, mem_Icc] at ha ⊢
    · omega
    · omega
    · omega
    · omega
    · congr 1; omega

/-- `∑_{a=1}^{p-1} f(a) = ∑_{t=1}^{(p-1)/2} (f(2t) + f(p - 2t))` for odd `p`. -/
lemma split_parity {p : ℕ} (hp : p % 2 = 1) (f : ℕ → M) :
    ∑ a ∈ Icc 1 (p - 1), f a = ∑ t ∈ Icc 1 ((p - 1) / 2), (f (2 * t) + f (p - 2 * t)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (Icc 1 (p - 1)) (fun a => a % 2 = 0)]
  congr 1
  · refine sum_nbij' (fun a => a / 2) (fun t => 2 * t) ?_ ?_ ?_ ?_ ?_ <;>
      intro a ha <;> simp only [mem_filter, mem_Icc] at ha ⊢
    · omega
    · omega
    · omega
    · omega
    · congr 1; omega
  · refine sum_nbij' (fun a => (p - a) / 2) (fun t => p - 2 * t) ?_ ?_ ?_ ?_ ?_ <;>
      intro a ha <;> simp only [mem_filter, mem_Icc] at ha ⊢
    · omega
    · omega
    · omega
    · omega
    · congr 1; omega

/-- The even part of a sum over `[1, M]`. -/
lemma sum_even_part (K : ℕ) (g : ℕ → M) :
    ∑ t ∈ Icc 1 K, (if t % 2 = 0 then g t else 0) = ∑ s ∈ Icc 1 (K / 2), g (2 * s) := by
  rw [← sum_filter]
  refine sum_nbij' (fun t => t / 2) (fun s => 2 * s) ?_ ?_ ?_ ?_ ?_ <;>
    intro a ha <;> simp only [mem_filter, mem_Icc] at ha ⊢
  · omega
  · omega
  · omega
  · omega
  · congr 1; omega

/-- The initial part of a sum over `[1, K]`. -/
lemma sum_initial_part (K L : ℕ) (h : L ≤ K) (g : ℕ → M) :
    ∑ t ∈ Icc 1 K, (if t ≤ L then g t else 0) = ∑ t ∈ Icc 1 L, g t := by
  rw [← sum_filter]; congr 1; ext t; simp only [mem_filter, mem_Icc]; omega

end split

/-! ## Characters on the two halves -/

variable {p : ℕ} [hp : Fact p.Prime]

lemma prime_odd (hp2 : p ≠ 2) : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)

omit hp in
lemma half_div_two : (p - 1) / 2 / 2 = (p - 1) / 4 := by rw [Nat.div_div_eq_div_mul]

section char

variable {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R)

lemma char_two_mul (t : ℕ) : ψ ((2 * t : ℕ) : ZMod p) = ψ 2 * ψ t := by push_cast; rw [map_mul]

lemma char_sub (t : ℕ) (ht : t ≤ p) : ψ ((p - t : ℕ) : ZMod p) = ψ (-1) * ψ t := by
  rw [Nat.cast_sub ht, ZMod.natCast_self, zero_sub, ← map_mul, neg_one_mul]

lemma char_sub_two_mul (t : ℕ) (ht : 2 * t ≤ p) : ψ ((p - 2 * t : ℕ) : ZMod p) = ψ (-1) * ψ 2 * ψ t := by
  rw [char_sub ψ _ ht, char_two_mul, mul_assoc]

/-- **Half and quarter.** `S_ψ(1/2) = ψ(2) S_ψ(1/4) + ψ(-1) ψ(2) (S_ψ(1/2) - S_ψ(1/4))`. -/
theorem hsum_eq (hp2 : p ≠ 2) :
    hsum p ψ = ψ 2 * qsum p ψ + ψ (-1) * ψ 2 * (hsum p ψ - qsum p ψ) := by
  have hpo := prime_odd hp2
  set K := (p - 1) / 2
  have hK : K / 2 = (p - 1) / 4 := half_div_two
  have h1 : hsum p ψ = ∑ a ∈ Icc 1 (p - 1), (if a ≤ K then ψ a else 0) := by
    rw [← sum_filter]; unfold hsum; congr 1; ext a; simp only [mem_filter, mem_Icc]; omega
  have hsplit := split_parity hpo (fun a => if a ≤ K then ψ (a : ZMod p) else 0)
  rw [← h1] at hsplit
  have hterm : ∀ t ∈ Icc 1 K, ((if 2 * t ≤ K then ψ ((2 * t : ℕ) : ZMod p) else 0) +
      (if p - 2 * t ≤ K then ψ ((p - 2 * t : ℕ) : ZMod p) else 0)) =
      ψ 2 * (if t ≤ K / 2 then ψ t else 0) + ψ (-1) * ψ 2 * (ψ t - if t ≤ K / 2 then ψ t else 0) := by
    intro t ht
    simp only [mem_Icc] at ht
    rw [char_two_mul, char_sub_two_mul ψ t (by omega)]
    by_cases h : t ≤ K / 2
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]; ring
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h]; ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    sum_initial_part K (K / 2) (Nat.div_le_self _ _), hK] at hsplit
  exact hsplit

/-- **The transfer lemma.** For an odd character, `ψ(2) · 2 S_ψ(1/4) = (ψ(2) + 1) S_ψ(1/2)`. -/
theorem transfer (hp2 : p ≠ 2) (hodd : ψ (-1) = -1) : ψ 2 * (2 * qsum p ψ) = (ψ 2 + 1) * hsum p ψ := by
  have h := hsum_eq ψ hp2
  rw [hodd] at h
  linear_combination -h

/-- For an even character, `ψ(2)` fixes the half sum: `S_ψ(1/2) = ψ(2) S_ψ(1/2)`. -/
theorem hsum_even (hp2 : p ≠ 2) (heven : ψ (-1) = 1) : hsum p ψ = ψ 2 * hsum p ψ := by
  have h := hsum_eq ψ hp2
  rw [heven] at h
  linear_combination h

end char

/-! ## The Legendre symbol -/

local notation "χ" => quadraticChar (ZMod p)

lemma ringChar_ne (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2

lemma chi_neg_one_of_one (h1 : p % 4 = 1) : χ (-1) = 1 := by
  rw [quadraticChar_neg_one (ringChar_ne (by omega)), ZMod.card]; exact ZMod.χ₄_nat_one_mod_four h1

lemma chi_neg_one_of_three (h3 : p % 4 = 3) : χ (-1) = -1 := by
  rw [quadraticChar_neg_one (ringChar_ne (by omega)), ZMod.card]; exact ZMod.χ₄_nat_three_mod_four h3

lemma chi_two_sq (hp2 : p ≠ 2) : χ 2 * χ 2 = 1 := by
  rw [← sq]
  exact quadraticChar_sq_one (by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this))

lemma chi_two_cases (hp2 : p ≠ 2) : χ 2 = 1 ∨ χ 2 = -1 := by
  have h := chi_two_sq hp2
  have : (χ 2 - 1) * (χ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma kappa_eq : kappa p = qsum p χ := rfl

lemma half_eq : half p = hsum p χ := rfl

/-- `∑_{a=1}^{p-1} (a/p) = 0`. -/
lemma sum_leg (hp2 : p ≠ 2) : ∑ a ∈ Icc 1 (p - 1), leg p a = 0 := by
  have h := quadraticChar_sum_zero (ringChar_ne hp2)
  rw [AlternatingQuadratic.sum_zmod] at h
  have hr : range p = insert 0 (Icc 1 (p - 1)) := by
    have := hp.out.pos
    ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp)] at h
  simpa [leg] using h

/-- For `p ≡ 1 (mod 4)` the half sum vanishes. -/
theorem half_eq_zero (h1 : p % 4 = 1) : half p = 0 := by
  have hp2 : p ≠ 2 := by omega
  have h := split_refl (prime_odd hp2) (leg p)
  rw [sum_leg hp2] at h
  have hterm : ∀ t ∈ Icc 1 ((p - 1) / 2), leg p t + leg p (p - t) = 2 * leg p t := by
    intro t ht; simp only [mem_Icc] at ht
    unfold leg; rw [char_sub χ t (by omega), chi_neg_one_of_one h1]; ring
  rw [sum_congr rfl hterm, ← mul_sum] at h
  unfold half; linarith

/-- For `p ≡ 3 (mod 4)`: `2κ = (1 + (2/p)) H`. -/
theorem two_kappa (h3 : p % 4 = 3) : 2 * kappa p = (1 + χ 2) * half p := by
  have hp2 : p ≠ 2 := by omega
  have h := transfer χ hp2 (chi_neg_one_of_three h3)
  rw [← kappa_eq, ← half_eq] at h
  rcases chi_two_cases hp2 with h2 | h2 <;> rw [h2] at h ⊢ <;> linarith

/-- The sum `S(p)` of `AlternatingQuadratic` as a sum over `[1, p - 1]`. -/
lemma S_eq_sum : AlternatingQuadratic.S p = ∑ a ∈ Icc 1 (p - 1), (a : ℤ) * leg p a := by
  unfold AlternatingQuadratic.S
  rw [AlternatingQuadratic.sum_zmod]
  have hr : range p = insert 0 (Icc 1 (p - 1)) := by
    have := hp.out.pos
    ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp)]
  simp only [Nat.cast_zero, ZMod.val_zero, CharP.cast_eq_zero, mul_zero, zero_add]
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_Icc] at ha
  rw [ZMod.val_cast_of_lt (by omega), mul_comm]; rfl

/-- **The Bernoulli form of the half sum.** For `p ≡ 3 (mod 4)`, `p > 3`: `H = (2 - (2/p)) hB(p)`. -/
theorem half_eq_hB (hp3 : 3 < p) (h3 : p % 4 = 3) : half p = (2 - χ 2) * AlternatingQuadratic.hB p := by
  have hp2 : p ≠ 2 := by omega
  have hpo := prime_odd hp2
  have hm1 := chi_neg_one_of_three h3
  set K := (p - 1) / 2
  set Tt : ℤ := ∑ t ∈ Icc 1 K, (t : ℤ) * leg p t
  have hS := AlternatingQuadratic.S_eq (p := p) hp3
  -- reflection: `S = 2T - pH`
  have hA : AlternatingQuadratic.S p = 2 * Tt - p * half p := by
    rw [S_eq_sum, split_refl hpo]
    have : ∀ t ∈ Icc 1 K, ((t : ℕ) : ℤ) * leg p t + ((p - t : ℕ) : ℤ) * leg p (p - t) =
        2 * ((t : ℤ) * leg p t) - p * leg p t := by
      intro t ht; simp only [mem_Icc] at ht
      unfold leg; rw [char_sub χ t (by omega), hm1, Nat.cast_sub (by omega)]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]; rfl
  -- parity: `S = (2/p)(4T - pH)`
  have hB : AlternatingQuadratic.S p = χ 2 * (4 * Tt - p * half p) := by
    rw [S_eq_sum, split_parity hpo]
    have : ∀ t ∈ Icc 1 K, ((2 * t : ℕ) : ℤ) * leg p (2 * t) + ((p - 2 * t : ℕ) : ℤ) * leg p (p - 2 * t) =
        χ 2 * (4 * ((t : ℤ) * leg p t) - p * leg p t) := by
      intro t ht; simp only [mem_Icc] at ht
      unfold leg; rw [char_two_mul, char_sub_two_mul χ t (by omega), hm1, Nat.cast_sub (by omega)]; push_cast; ring
    rw [sum_congr rfl this, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum]; rfl
  have h22 := chi_two_sq (p := p) hp2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : (p : ℤ) * half p = (p : ℤ) * ((2 - χ 2) * AlternatingQuadratic.hB p) := by
    linear_combination (-χ 2) * hB + 2 * hA + (χ 2 - 2) * hS - (4 * Tt - p * half p) * h22
  exact mul_left_cancel₀ hp0 key

end BandIndex
