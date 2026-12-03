module

public import BandIndex.Main

public section

/-! # Half-range Jacobsthal sums -/

open Finset

namespace BandIndex

variable {p : ℕ} [hp : Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

/-- `∑_y χ(y) χ(y + D) = -1` for `D ≠ 0`. -/
lemma sum_chi_mul_shift (hp2 : p ≠ 2) (D : ZMod p) (hD : D ≠ 0) : ∑ y : ZMod p, χ y * χ (y + D) = -1 := by
  have hc := ringChar_ne (p := p) hp2
  have hnD : -D ≠ 0 := neg_ne_zero.2 hD
  rw [← Fintype.sum_bijective (fun x => -D * x) (mulLeft_bijective₀ _ hnD) (fun x => χ (-D) * χ D * (χ x * χ (1 - x)))
    _ (fun x => by rw [show -D * x + D = D * (1 - x) by ring, map_mul, map_mul]; ring)]
  rw [← mul_sum]
  have hJ : ∑ x : ZMod p, χ x * χ (1 - x) = -χ (-1) := by
    have := jacobiSum_nontrivial_inv (quadraticChar_ne_one hc)
    rwa [(quadraticChar_isQuadratic (ZMod p)).inv] at this
  rw [hJ, ← map_mul, show -D * D = -1 * D ^ 2 by ring, map_mul, quadraticChar_sq_one' hD, mul_one]
  have h1 : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, show (-1 : ZMod p) * -1 = 1 ^ 2 by ring]; exact quadraticChar_sq_one' one_ne_zero
  linear_combination -h1

/-- `∑_z χ(z² + D) = -1` for `D ≠ 0`. -/
lemma sum_chi_sq_add (hp2 : p ≠ 2) (D : ZMod p) (hD : D ≠ 0) : ∑ z : ZMod p, χ (z ^ 2 + D) = -1 := by
  rw [AlternatingQuadratic.sum_sq_fibre hp2 (fun y => χ (y + D))]
  simp only [add_mul, one_mul, sum_add_distrib, sum_chi_mul_shift hp2 D hD]
  rw [Fintype.sum_equiv (Equiv.addRight D) (fun x => χ (x + D)) (fun y => χ y) (fun _ => rfl),
    quadraticChar_sum_zero (ringChar_ne hp2), add_zero]

/-- `2 ∑_{x=1}^{(p-1)/2} χ(x² + D) = -1 - χ(D)` for `D ≠ 0`. -/
lemma half_sum_sq_add (hp2 : p ≠ 2) (D : ZMod p) (hD : D ≠ 0) :
    2 * ∑ x ∈ Icc 1 ((p - 1) / 2), χ ((x : ZMod p) ^ 2 + D) = -1 - χ D := by
  have h := sum_chi_sq_add hp2 D hD
  rw [AlternatingQuadratic.sum_zmod] at h
  have hr : range p = insert 0 (Icc 1 (p - 1)) := by
    have := hp.out.pos
    ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp), split_refl (prime_odd hp2)] at h
  have hterm : ∀ t ∈ Icc 1 ((p - 1) / 2), χ (((t : ℕ) : ZMod p) ^ 2 + D) + χ (((p - t : ℕ) : ZMod p) ^ 2 + D) =
      2 * χ ((t : ZMod p) ^ 2 + D) := by
    intro t ht; simp only [mem_Icc] at ht
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring_nf
  rw [sum_congr rfl hterm, ← mul_sum] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  linarith

/-- The nonresidue indicator. -/
def nr (p : ℕ) [Fact p.Prime] (x : ℕ) : ℤ := if leg p x = -1 then 1 else 0

lemma leg_eq_nr {x : ℕ} (h1 : 1 ≤ x) (h2 : x < p) : leg p x = 1 - 2 * nr p x := by
  have hx : (x : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  unfold nr leg
  rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

lemma nr_zero : nr p 0 = 0 := by unfold nr leg; simp

lemma nr_one : nr p 1 = 0 := by unfold nr leg; simp

/-- **Reduction to nonresidues.** `2 H_D(p) = -1 - (D/p) - 4 ∑_{x ∈ 𝒩_{1/2}} ((x² + D)/p)`, where `𝒩_{1/2}` is the
set of nonresidues in `(0, p/2)`. -/
theorem Hj_reduction (hp2 : p ≠ 2) (D : ℤ) (hD : (D : ZMod p) ≠ 0) :
    2 * Hj p D = -1 - χ D - 4 * ∑ x ∈ (Icc 1 ((p - 1) / 2)).filter (fun x => leg p x = -1),
      χ ((x : ZMod p) ^ 2 + D) := by
  have h := half_sum_sq_add hp2 (D : ZMod p) hD
  rw [sum_filter]
  have hterm : ∀ x ∈ Icc 1 ((p - 1) / 2), χ ((x : ZMod p) ^ 3 + D * x) =
      χ ((x : ZMod p) ^ 2 + D) - 2 * (if leg p x = -1 then χ ((x : ZMod p) ^ 2 + D) else 0) := by
    intro x hx; simp only [mem_Icc] at hx
    rw [show (x : ZMod p) ^ 3 + D * x = x * (x ^ 2 + D) by ring, map_mul]
    have := leg_eq_nr (p := p) (x := x) hx.1 (by omega)
    unfold leg nr at this
    split_ifs with hn
    · rw [this, ite_eq_left hn]; ring
    · rw [this, ite_eq_right hn]; ring
  unfold Hj; rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
  linarith

/-- **Reduction, `D = 1`.** `H_1(p) = -1 - 2 ∑_{x ∈ 𝒩_{1/2}} ((x² + 1)/p)`. -/
theorem Hj_one_reduction (hp2 : p ≠ 2) :
    Hj p 1 = -1 - 2 * ∑ x ∈ (Icc 1 ((p - 1) / 2)).filter (fun x => leg p x = -1), χ ((x : ZMod p) ^ 2 + 1) := by
  have h := Hj_reduction hp2 1 (by simp)
  simp only [Int.cast_one, map_one] at h
  linarith

/-- **Reduction, `D = -1`.** For `p ≡ 3 (mod 4)`, `H_{-1}(p) = -2 ∑_{x ∈ 𝒩_{1/2}} ((x² - 1)/p)`. -/
theorem Hj_neg_one_reduction (h3 : p % 4 = 3) :
    Hj p (-1) = -2 * ∑ x ∈ (Icc 1 ((p - 1) / 2)).filter (fun x => leg p x = -1), χ ((x : ZMod p) ^ 2 - 1) := by
  have hp2 : p ≠ 2 := by omega
  have h := Hj_reduction hp2 (-1) (by simp)
  simp only [Int.cast_neg, Int.cast_one, chi_neg_one_of_three h3, ← sub_eq_add_neg] at h
  linarith

/-! ## The exact mod `8` formula -/

omit hp in
lemma sum_Icc_first {M : Type*} [AddCommMonoid M] (K : ℕ) (hK : 1 ≤ K) (f : ℕ → M) :
    ∑ x ∈ Icc 1 K, f x = f 1 + ∑ x ∈ Icc 2 K, f x := by
  have : Icc 1 K = insert 1 (Icc 2 K) := by ext x; simp only [mem_insert, mem_Icc]; omega
  rw [this, sum_insert (by simp)]

omit hp in
lemma sum_Icc_last {M : Type*} [AddCommMonoid M] (K : ℕ) (hK : 1 ≤ K) (f : ℕ → M) :
    ∑ x ∈ Icc 1 K, f x = ∑ x ∈ Icc 1 (K - 1), f x + f K := by
  have : Icc 1 K = insert K (Icc 1 (K - 1)) := by ext x; simp only [mem_insert, mem_Icc]; omega
  rw [this, sum_insert (by simp; omega), add_comm]

omit hp in
lemma sum_Icc_shift {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    ∑ x ∈ Icc 2 K, f x = ∑ y ∈ Icc 1 (K - 1), f (y + 1) := by
  refine sum_nbij' (fun x => x - 1) (fun y => y + 1) ?_ ?_ ?_ ?_ ?_ <;>
    intro a ha <;> simp only [mem_Icc] at ha ⊢
  · omega
  · omega
  · omega
  · omega
  · congr 1; omega

lemma ite_and_eq (a b : Prop) [Decidable a] [Decidable b] :
    (if a ∧ b then (1 : ℤ) else 0) = (if a then 1 else 0) * (if b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

lemma nu2_eq : (nu2 p : ℤ) = ∑ y ∈ Icc 1 ((p - 1) / 2 - 1), nr p y * nr p (y + 1) := by
  unfold nu2; rw [card_filter]; push_cast
  exact sum_congr rfl fun y _ => ite_and_eq _ _

lemma nu3_eq : (nu3 p : ℤ) = ∑ x ∈ Icc 2 ((p - 1) / 2 - 1), nr p (x - 1) * nr p x * nr p (x + 1) := by
  unfold nu3; rw [card_filter]; push_cast
  refine sum_congr rfl fun y _ => ?_
  rw [ite_and_eq, ite_and_eq]; unfold nr; ring

/-- At `K = (p-1)/2` with `p ≡ 3 (mod 4)`, `K` and `K + 1` are not both nonresidues. -/
lemma nr_K_mul (h3 : p % 4 = 3) : nr p ((p - 1) / 2) * nr p ((p - 1) / 2 + 1) = 0 := by
  have hK : (p - 1) / 2 + 1 = p - (p - 1) / 2 := by omega
  have hl : leg p ((p - 1) / 2 + 1) = -leg p ((p - 1) / 2) := by
    unfold leg; rw [hK, char_sub χ _ (by omega), chi_neg_one_of_three h3]; ring
  unfold nr; rw [hl]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- **The exact mod `8` formula.** For `p ≡ 3 (mod 4)`, `p > 3`:
`H_{-1}(p) = H(p) - (p - 1)/2 + 8 (ν₂(p) - ν₃(p))`. -/
theorem Hj_neg_one_exact (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Hj p (-1) = half p - ((p - 1) / 2 : ℕ) + 8 * ((nu2 p : ℤ) - nu3 p) := by
  set K := (p - 1) / 2 with hKdef
  have hK3 : 3 ≤ K := by omega
  rw [Hj_neg_one_reduction h3, sum_filter]
  -- the summand in terms of the indicators
  have hterm : ∀ x ∈ Icc 1 K, (if leg p x = -1 then χ ((x : ZMod p) ^ 2 - 1) else 0) =
      nr p x - 2 * (nr p x * nr p (x - 1)) - 2 * (nr p x * nr p (x + 1)) + 4 * (nr p (x - 1) * nr p x * nr p (x + 1)) := by
    intro x hx; simp only [mem_Icc] at hx
    rcases Nat.lt_or_ge x 2 with hx1 | hx2
    · have : x = 1 := by omega
      subst this; rw [nr_one]; unfold leg; simp
    · have hm := leg_eq_nr (p := p) (x := x - 1) (by omega) (by omega)
      have hp' := leg_eq_nr (p := p) (x := x + 1) (by omega) (by omega)
      have hf : χ ((x : ZMod p) ^ 2 - 1) = leg p (x - 1) * leg p (x + 1) := by
        unfold leg; rw [← map_mul]; push_cast [Nat.cast_sub (show 1 ≤ x by omega)]; ring_nf
      by_cases h : leg p x = -1
      · have hnx : nr p x = 1 := by simp [nr, h]
        rw [ite_eq_left h, hf, hm, hp', hnx]; ring
      · have hnx : nr p x = 0 := by simp [nr, h]
        rw [ite_eq_right h, hnx]; ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  -- the four sums
  have hS1 : half p = K - 2 * ∑ x ∈ Icc 1 K, nr p x := by
    unfold half
    rw [← hKdef, sum_congr rfl fun x hx => leg_eq_nr (p := p) (x := x) (by simp at hx; omega) (by simp at hx; omega),
      sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hP1 : ∑ x ∈ Icc 1 K, nr p x * nr p (x - 1) = nu2 p := by
    rw [nu2_eq, sum_Icc_first K (by omega), sum_Icc_shift, ← hKdef]
    simp only [nr_one, zero_mul, zero_add, Nat.add_sub_cancel]
    exact sum_congr rfl fun y _ => mul_comm _ _
  have hP2 : ∑ x ∈ Icc 1 K, nr p x * nr p (x + 1) = nu2 p := by
    rw [nu2_eq, sum_Icc_last K (by omega), nr_K_mul h3, add_zero]
  have hP3 : ∑ x ∈ Icc 1 K, nr p (x - 1) * nr p x * nr p (x + 1) = nu3 p := by
    rw [nu3_eq, sum_Icc_last K (by omega), sum_Icc_first (K - 1) (by omega), ← hKdef]
    have := nr_K_mul (p := p) h3
    rw [← hKdef] at this
    simp only [Nat.sub_self, nr_zero, zero_mul, zero_add]
    linear_combination nr p (K - 1) * this
  rw [hP1, hP2, hP3]
  linarith

/-- `(2/p) = 1` for `p ≡ 7 (mod 8)` and `(2/p) = -1` for `p ≡ 3 (mod 8)`. -/
lemma chi_two_val (hp2 : p ≠ 2) : χ 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  rw [quadraticChar_two (ringChar_ne hp2), ZMod.card, ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by
    have := prime_odd hp2; omega)]

/-- **The mod `8` law.** For `p ≡ 3 (mod 4)`, `p > 3`: `H_{-1}(p) ≡ (p + 3)/2 + (2/p) hB(p) (mod 8)`. -/
theorem Hj_neg_one_modEq (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Hj p (-1) ≡ ((p + 3) / 2 : ℕ) + χ 2 * AlternatingQuadratic.hB p [ZMOD 8] := by
  have hp2 : p ≠ 2 := by omega
  rw [Hj_neg_one_exact hp3 h3, half_eq_hB hp3 h3, chi_two_val hp2]
  obtain ⟨hodd, -⟩ := AlternatingQuadratic.A_three_mod_four (p := p) hp3 h3
  obtain ⟨k, hk⟩ := hodd
  rw [hk]
  have h8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h
  · rw [ite_eq_right (by omega)]
    have e1 : ((p - 1) / 2 : ℕ) = 4 * (p / 8) + 1 := by omega
    have e2 : ((p + 3) / 2 : ℕ) = 4 * (p / 8) + 3 := by omega
    rw [e1, e2]; push_cast
    exact Int.modEq_iff_dvd.2 ⟨-(k : ℤ) + (p / 8 : ℕ) - (nu2 p - nu3 p : ℤ), by push_cast; ring⟩
  · rw [ite_eq_left (by omega)]
    have e1 : ((p - 1) / 2 : ℕ) = 4 * (p / 8) + 3 := by omega
    have e2 : ((p + 3) / 2 : ℕ) = 4 * (p / 8) + 5 := by omega
    rw [e1, e2]; push_cast
    exact Int.modEq_iff_dvd.2 ⟨(p / 8 : ℕ) + 1 - (nu2 p - nu3 p : ℤ), by push_cast; ring⟩

/-- **The mod `4` laws.** For `p ≡ 3 (mod 4)`, `p > 3`: `H_1(p) ≡ hB(p)` and `H_{-1}(p) ≡ hB(p) + 1 (mod 4)`. -/
theorem Hj_mod_four (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Hj p 1 ≡ AlternatingQuadratic.hB p [ZMOD 4] ∧ Hj p (-1) ≡ AlternatingQuadratic.hB p + 1 [ZMOD 4] := by
  have hp2 : p ≠ 2 := by omega
  set K := (p - 1) / 2 with hKdef
  obtain ⟨hodd, -⟩ := AlternatingQuadratic.A_three_mod_four (p := p) hp3 h3
  obtain ⟨k, hk⟩ := hodd
  have hH := half_eq_hB hp3 h3
  have h2 := chi_two_val (p := p) hp2
  -- `H = K - 2 |𝒩_{1/2}|`
  have hS1 : half p = K - 2 * ∑ x ∈ Icc 1 K, nr p x := by
    unfold half
    rw [← hKdef, sum_congr rfl fun x hx => leg_eq_nr (p := p) (x := x) (by simp at hx; omega) (by simp at hx; omega),
      sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  constructor
  · -- each `((x² + 1)/p)` is odd, so the sum over `𝒩_{1/2}` has the parity of `|𝒩_{1/2}|`
    have hpar : (2 : ℤ) ∣ ∑ x ∈ (Icc 1 K).filter (fun x => leg p x = -1), χ ((x : ZMod p) ^ 2 + 1)
        - ∑ x ∈ Icc 1 K, nr p x := by
      rw [sum_filter]; unfold nr; rw [← sum_sub_distrib]
      refine dvd_sum fun x hx => ?_
      split_ifs with h
      · have hne : (x : ZMod p) ^ 2 + 1 ≠ 0 := by
          intro h0
          have : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination -h0⟩
          have := (quadraticChar_one_iff_isSquare (show (-1 : ZMod p) ≠ 0 by simp)).2 this
          rw [chi_neg_one_of_three h3] at this; norm_num at this
        rcases quadraticChar_dichotomy hne with e | e <;> rw [e] <;> norm_num
      · simp
    obtain ⟨c, hc⟩ := hpar
    rw [Hj_one_reduction hp2, ← hKdef]
    have hHk : half p = (2 - χ 2) * (2 * k + 1) := by rw [hH, hk]
    rcases (show p % 8 = 3 ∨ p % 8 = 7 by omega) with h | h
    · rw [ite_eq_right (by omega)] at h2
      rw [h2] at hHk
      have e1 : (K : ℤ) = 4 * (p / 8 : ℕ) + 1 := by exact_mod_cast (show K = 4 * (p / 8) + 1 by omega)
      rw [hk]
      exact Int.modEq_iff_dvd.2 ⟨-k + (p / 8 : ℕ) + c, by linear_combination 2 * hc + hS1 - hHk + e1⟩
    · rw [ite_eq_left (by omega)] at h2
      rw [h2] at hHk
      have e1 : (K : ℤ) = 4 * (p / 8 : ℕ) + 3 := by exact_mod_cast (show K = 4 * (p / 8) + 3 by omega)
      rw [hk]
      exact Int.modEq_iff_dvd.2 ⟨(p / 8 : ℕ) + 1 + c, by linear_combination 2 * hc + hS1 - hHk + e1⟩
  · rw [Hj_neg_one_exact hp3 h3, hH, hk]
    rcases (show p % 8 = 3 ∨ p % 8 = 7 by omega) with h | h
    · rw [ite_eq_right (by omega)] at h2; rw [h2]
      have e1 : ((p - 1) / 2 : ℕ) = 4 * (p / 8) + 1 := by omega
      rw [e1]; push_cast
      exact Int.modEq_iff_dvd.2 ⟨-(k : ℤ) - 2 * (nu2 p - nu3 p : ℤ) + (p / 8 : ℕ), by push_cast; ring⟩
    · rw [ite_eq_left (by omega)] at h2; rw [h2]
      have e1 : ((p - 1) / 2 : ℕ) = 4 * (p / 8) + 3 := by omega
      rw [e1]; push_cast
      exact Int.modEq_iff_dvd.2 ⟨(p / 8 : ℕ) + 1 - 2 * (nu2 p - nu3 p : ℤ), by push_cast; ring⟩

end BandIndex
