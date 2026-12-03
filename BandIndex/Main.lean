module

public import BandIndex.Level

public section

/-! # The level-two theorem -/

open Finset Complex

namespace BandIndex

/-- `T(p) = (m₀ - m₂) + i (m₁ - m₃)`. -/
theorem T_eq_counts (p : ℕ) :
    T p = (((m p 0 : ℤ) - m p 2 : ℤ) : ℂ) + I * (((m p 1 : ℤ) - m p 3 : ℤ) : ℂ) := by
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  have hmod : ∀ k : ℕ, I ^ k = I ^ (k % 4) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hI4, one_pow, one_mul]
  have hsplit : ∀ k : ℕ, I ^ k = ∑ j ∈ range 4, if k % 4 = j then I ^ j else 0 := by
    intro k; rw [hmod k, sum_ite_eq]; simp [Nat.mod_lt k (show 0 < 4 by norm_num)]
  unfold T
  rw [sum_congr rfl fun n _ => hsplit (n ^ 2 / p), sum_comm]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hm : ∀ j, (((Icc 1 (p - 1)).filter fun n => n ^ 2 / p % 4 = j).card : ℂ) = (m p j : ℂ) := fun j => rfl
  rw [hm, hm, hm, hm]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  push_cast; ring_nf; rw [I_sq, hI3]; ring

variable {p : ℕ} [hp : Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

/-- **The level-two theorem, `p ≡ 1 (mod 4)`.** `m₀ - m₂ = 2κ(p)` and `m₁ = m₃`. -/
theorem level_two_one (h1 : p % 4 = 1) : (m p 0 : ℤ) - m p 2 = 2 * kappa p ∧ m p 1 = m p 3 := by
  obtain ⟨a, b, c, d⟩ := counts_one (p := p) h1
  exact ⟨by linarith, by exact_mod_cast (show (m p 1 : ℤ) = m p 3 by linarith)⟩

/-- **The level-two theorem, `p ≡ 3 (mod 4)`.** `m₀ - m₂ = (2 - (2/p)) hB(p)` and `m₁ - m₃ = 1`. -/
theorem level_two_three (hp3 : 3 < p) (h3 : p % 4 = 3) :
    (m p 0 : ℤ) - m p 2 = (2 - χ 2) * AlternatingQuadratic.hB p ∧ (m p 1 : ℤ) - m p 3 = 1 := by
  obtain ⟨a, b, c, d⟩ := counts_three (p := p) h3
  have hH := half_eq_hB hp3 h3
  exact ⟨by linarith, by linarith⟩

/-- `m₀ + m₂ = m₁ + m₃ = (p - 1)/2`. -/
theorem counts_sum (hp2 : p ≠ 2) : m p 0 + m p 2 = (p - 1) / 2 ∧ m p 1 + m p 3 = (p - 1) / 2 := by
  have hpo := prime_odd hp2
  have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h with h | h
  · obtain ⟨a, b, c, d⟩ := counts_one (p := p) h
    constructor
    · have : (m p 0 : ℤ) + m p 2 = ((p - 1) / 2 : ℕ) := by linarith
      exact_mod_cast this
    · have : (m p 1 : ℤ) + m p 3 = ((p - 1) / 2 : ℕ) := by linarith
      exact_mod_cast this
  · obtain ⟨a, b, c, d⟩ := counts_three (p := p) h
    constructor
    · have : (m p 0 : ℤ) + m p 2 = ((p - 1) / 2 : ℕ) := by linarith
      exact_mod_cast this
    · have : (m p 1 : ℤ) + m p 3 = ((p - 1) / 2 : ℕ) := by linarith
      exact_mod_cast this

/-- **`T(p)`, `p ≡ 1 (mod 4)`.** `∑_{n=1}^{p-1} i^{⌊n²/p⌋} = 2κ(p)`. -/
theorem T_one (h1 : p % 4 = 1) : T p = 2 * (kappa p : ℂ) := by
  obtain ⟨h02, h13⟩ := level_two_one (p := p) h1
  rw [T_eq_counts, h02, h13]; push_cast; ring

/-- **`T(p)`, `p ≡ 3 (mod 4)`, `p > 3`.** `∑_{n=1}^{p-1} i^{⌊n²/p⌋} = (2 - (2/p)) hB(p) + i`. -/
theorem T_three (hp3 : 3 < p) (h3 : p % 4 = 3) :
    T p = ((2 - χ 2) * AlternatingQuadratic.hB p : ℤ) + I := by
  obtain ⟨h02, h13⟩ := level_two_three (p := p) hp3 h3
  rw [T_eq_counts, h02, h13]; push_cast; ring

/-- `κ(p) ≡ ⌊(p-1)/4⌋ (mod 2)`. -/
lemma kappa_modEq_two : kappa p ≡ ((p - 1) / 4 : ℕ) [ZMOD 2] := by
  have hd : (2 : ℤ) ∣ ∑ n ∈ Icc 1 ((p - 1) / 4), (leg p n - 1) := by
    refine dvd_sum fun n hn => ?_
    simp only [mem_Icc] at hn
    have hn0 : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    unfold leg
    rcases quadraticChar_dichotomy hn0 with h | h <;> rw [h] <;> norm_num
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hd
  exact (Int.modEq_iff_dvd.2 hd).symm

/-- **The congruence.** For `p ≡ 1 (mod 4)`, `2κ(p) ≡ (p - 1)/2 (mod 4)`. -/
theorem two_kappa_modEq (h1 : p % 4 = 1) : 2 * kappa p ≡ ((p - 1) / 2 : ℕ) [ZMOD 4] := by
  have h := (kappa_modEq_two (p := p)).mul_left' (c := 2)
  rw [show (2 : ℤ) * 2 = 4 by norm_num] at h
  have : ((p - 1) / 2 : ℕ) = 2 * ((p - 1) / 4) := by omega
  rw [this]; push_cast; exact h

end BandIndex
