module

public import BandIndex.Defs

public section

/-! # Reflection, the parity sum, and the alternating sum of `⌊√(jm)⌋` (any odd `m`) -/

open Finset

namespace BandIndex

/-- Sums over `[1, m - 1]` are invariant under `n ↦ m - n`. -/
lemma sum_reflect {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ n ∈ Icc 1 (m - 1), f (m - n) = ∑ n ∈ Icc 1 (m - 1), f n := by
  refine sum_nbij' (fun n => m - n) (fun n => m - n) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
    intro n hn <;> simp only [mem_Icc] at hn ⊢ <;> omega

/-- **Reflection.** `⌊(m - n)²/m⌋ + 2n = m + ⌊n²/m⌋` for `0 < m`, `n ≤ m`. -/
theorem reflection {m n : ℕ} (hm : 0 < m) (hn : n ≤ m) : (m - n) ^ 2 / m + 2 * n = m + n ^ 2 / m := by
  have key : (m - n) ^ 2 + m * (2 * n) = n ^ 2 + m * m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left]; ring
  have h1 := Nat.add_mul_div_left ((m - n) ^ 2) (2 * n) hm
  have h2 := Nat.add_mul_div_left (n ^ 2) m hm
  rw [key] at h1; omega

/-- **The parity sum.** For odd `m`, `∑_{n=1}^{m-1} (-1)^{⌊n²/m⌋} = 0`. -/
theorem parity_sum {m : ℕ} (hm : m % 2 = 1) : ∑ n ∈ Icc 1 (m - 1), (-1 : ℤ) ^ (n ^ 2 / m) = 0 := by
  have hflip : ∀ n ∈ Icc 1 (m - 1), (-1 : ℤ) ^ ((m - n) ^ 2 / m) = -(-1 : ℤ) ^ (n ^ 2 / m) := by
    intro n hn
    have hr := reflection (m := m) (n := n) (by omega) (by simp at hn; omega)
    have : (-1 : ℤ) ^ ((m - n) ^ 2 / m) * (-1) ^ (2 * n) = (-1) ^ m * (-1) ^ (n ^ 2 / m) := by
      rw [← pow_add, ← pow_add, hr]
    rw [pow_mul, neg_one_sq, one_pow, mul_one, Odd.neg_one_pow (Nat.odd_iff.2 hm)] at this
    rw [this]; ring
  have h := sum_reflect m (fun n => (-1 : ℤ) ^ (n ^ 2 / m))
  rw [sum_congr rfl hflip, sum_neg_distrib] at h
  linarith

/-- An alternating tail: `∑_{j ∈ [c, c + d)} (-1)^{j+1}` is `0` for even `d` and `(-1)^{c+1}` for odd `d`. -/
lemma alt_tail (c d : ℕ) :
    ∑ j ∈ Ico c (c + d), (-1 : ℤ) ^ (j + 1) = if d % 2 = 0 then 0 else (-1) ^ (c + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have e : (-1 : ℤ) ^ (c + (k + k) + 1) = (-1) ^ (c + 1) := by
        rw [show c + (k + k) + 1 = (c + 1) + 2 * k by ring, pow_add, pow_mul]; simp
      simp only [show (k + k) % 2 = 0 by omega, show (k + k + 1) % 2 = 1 by omega, e]; simp
    · have e : (-1 : ℤ) ^ (c + (2 * k + 1) + 1) = -(-1) ^ (c + 1) := by
        rw [show c + (2 * k + 1) + 1 = (c + 1) + 1 + 2 * k by ring, pow_add, pow_add, pow_mul]; simp
      simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega, e]; simp

/-- The ceiling `⌈a/m⌉ = ⌊(a + m - 1)/m⌋`. -/
def cdiv (a m : ℕ) : ℕ := (a + (m - 1)) / m

lemma le_iff_cdiv_le {a m j : ℕ} (hm : 0 < m) : a ≤ j * m ↔ cdiv a m ≤ j := by
  unfold cdiv; rw [Nat.div_le_iff_le_mul_add_pred hm, mul_comm m j]
  constructor <;> intro h <;> linarith

lemma cdiv_reflect {m n : ℕ} (hm : 0 < m) (hn : n ≤ m) : cdiv ((m - n) ^ 2) m + 2 * n = m + cdiv (n ^ 2) m := by
  unfold cdiv
  have key : (m - n) ^ 2 + (m - 1) + m * (2 * n) = n ^ 2 + (m - 1) + m * m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left]
    have e : k ^ 2 + (n + k) * (2 * n) = n ^ 2 + (n + k) * (n + k) := by ring
    linarith
  have h1 := Nat.add_mul_div_left ((m - n) ^ 2 + (m - 1)) (2 * n) hm
  have h2 := Nat.add_mul_div_left (n ^ 2 + (m - 1)) m hm
  rw [key] at h1; omega

/-- **The alternating sum of `⌊√(jm)⌋`.** For odd `m`, `∑_{j=1}^{m} (-1)^{j+1} ⌊√(jm)⌋ = (m + 1)/2`. -/
theorem alt_sqrt_sum {m : ℕ} (hm : m % 2 = 1) :
    ∑ j ∈ Icc 1 m, (-1 : ℤ) ^ (j + 1) * (Nat.sqrt (j * m) : ℤ) = ((m + 1) / 2 : ℕ) := by
  have hm0 : 0 < m := by omega
  -- `⌊√(jm)⌋` counts the `n ∈ [1, m]` with `n² ≤ jm`
  have hsq : ∀ j ∈ Icc 1 m, (Nat.sqrt (j * m) : ℤ) = ∑ n ∈ Icc 1 m, if n ^ 2 ≤ j * m then (1 : ℤ) else 0 := by
    intro j hj
    rw [sum_boole]
    have hle : Nat.sqrt (j * m) ≤ m := by
      simp only [mem_Icc] at hj
      exact (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right m hj.2)).trans_eq (Nat.sqrt_eq m)
    have : (Icc 1 m).filter (fun n => n ^ 2 ≤ j * m) = Icc 1 (Nat.sqrt (j * m)) := by
      ext n; simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, Nat.le_sqrt'.2 h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hle⟩, Nat.le_sqrt'.1 h2⟩
    rw [this]; simp
  rw [sum_congr rfl fun j hj => by rw [hsq j hj]]
  simp_rw [mul_sum]; rw [sum_comm]
  -- the inner sum is the indicator that `⌈n²/m⌉` is odd
  have hin : ∀ n ∈ Icc 1 m, ∑ j ∈ Icc 1 m, (-1 : ℤ) ^ (j + 1) * (if n ^ 2 ≤ j * m then 1 else 0) =
      if cdiv (n ^ 2) m % 2 = 1 then 1 else 0 := by
    intro n hn
    simp only [mem_Icc] at hn
    set c := cdiv (n ^ 2) m
    have hc1 : 1 ≤ c := by
      by_contra h0
      have h1 := (le_iff_cdiv_le (a := n ^ 2) (j := 0) hm0).2 (by omega)
      have : 0 < n ^ 2 := pow_pos (by omega) 2
      omega
    have hcm : c ≤ m := (le_iff_cdiv_le hm0).1 (by nlinarith [hn.2])
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    have hf : (Icc 1 m).filter (fun j => n ^ 2 ≤ j * m) = Ico c (c + (m + 1 - c)) := by
      ext j; simp only [mem_filter, mem_Icc, mem_Ico, le_iff_cdiv_le hm0]; omega
    rw [hf, alt_tail]
    rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul,
        neg_one_sq, one_pow]
  rw [sum_congr rfl hin]
  -- pair `n` with `m - n`
  set e : ℕ → ℤ := fun n => if cdiv (n ^ 2) m % 2 = 1 then 1 else 0
  have hsplit : Icc 1 m = insert m (Icc 1 (m - 1)) := by
    ext n; simp only [mem_insert, mem_Icc]; omega
  rw [show (∑ n ∈ Icc 1 m, if cdiv (n ^ 2) m % 2 = 1 then (1 : ℤ) else 0) = ∑ n ∈ Icc 1 m, e n from rfl,
    hsplit, sum_insert (by simp; omega)]
  have hem : e m = 1 := by
    have hc : cdiv (m ^ 2) m = m := by
      unfold cdiv
      rw [show m ^ 2 + (m - 1) = (m - 1) + m * m by ring, Nat.add_mul_div_left _ _ hm0,
        Nat.div_eq_of_lt (by omega), zero_add]
    simp [e, hc, hm]
  have hpair : ∀ n ∈ Icc 1 (m - 1), e (m - n) = 1 - e n := by
    intro n hn
    have := cdiv_reflect (m := m) (n := n) hm0 (by simp at hn; omega)
    simp only [e]
    split_ifs with h1 h2 h2 <;> omega
  have hs := sum_reflect m e
  rw [sum_congr rfl hpair, sum_sub_distrib, sum_const, Nat.card_Icc] at hs
  rw [hem]
  have : ((m + 1) / 2 : ℕ) = (m - 1) / 2 + 1 := by omega
  rw [this, Nat.cast_add, Nat.cast_one]
  have h2 : (((m - 1 + 1 - 1 : ℕ)) : ℤ) = 2 * (((m - 1) / 2 : ℕ) : ℤ) := by
    have : m - 1 + 1 - 1 = 2 * ((m - 1) / 2) := by omega
    exact_mod_cast this
  simp only [nsmul_eq_mul, mul_one] at hs
  rw [h2] at hs
  linarith

end BandIndex
