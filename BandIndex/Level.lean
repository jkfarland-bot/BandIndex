module

public import BandIndex.Half

public section

/-! # The level-two band sum -/

open Finset

namespace BandIndex

/-! ## The collapse and the contact with `k² mod 4p` -/

lemma sq_zmod_four (n : ℕ) : (n : ZMod 4) ^ 2 = ((n % 2 : ℕ) : ZMod 4) := by
  rw [← ZMod.natCast_mod n 4]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : n % 2 = n % 4 % 2 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
  rw [h2]
  interval_cases n % 4 <;> decide

lemma odd_sq_zmod_four {p : ℕ} (hp : p % 2 = 1) : (p : ZMod 4) * p = 1 := by
  rw [← ZMod.natCast_mod p 4]
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h <;> rw [h] <;> decide

/-- **The collapse.** For odd `p`, `⌊n²/p⌋ ≡ p (n² - ⟨n²⟩_p) (mod 4)`. -/
theorem collapse {p : ℕ} (hp : p % 2 = 1) (n : ℕ) :
    ((n ^ 2 / p : ℕ) : ZMod 4) = (p : ZMod 4) * ((n : ZMod 4) ^ 2 - ((n ^ 2 % p : ℕ) : ZMod 4)) := by
  have e := Nat.div_add_mod (n ^ 2) p
  have e4 : (p : ZMod 4) * ((n ^ 2 / p : ℕ) : ZMod 4) + ((n ^ 2 % p : ℕ) : ZMod 4) = (n : ZMod 4) ^ 2 := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod 4)) e
  rw [← e4]
  linear_combination (-((n ^ 2 / p : ℕ) : ZMod 4)) * odd_sq_zmod_four hp

/-- **Contact with `k² mod 4p`.** `k² mod 4p = p · (⌊k²/p⌋ mod 4) + (k² mod p)`. -/
theorem sq_mod_four_mul (p k : ℕ) (hp : 0 < p) : k ^ 2 % (4 * p) = p * (k ^ 2 / p % 4) + k ^ 2 % p := by
  set b := k ^ 2 / p
  set r := k ^ 2 % p
  have hr : r < p := Nat.mod_lt _ hp
  have hs : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : k ^ 2 = (p * (b % 4) + r) + (4 * p) * (b / 4) := by
    have h1 := Nat.div_add_mod (k ^ 2) p
    have h2 := Nat.div_add_mod b 4
    calc k ^ 2 = p * b + r := h1.symm
      _ = p * (4 * (b / 4) + b % 4) + r := by rw [h2]
      _ = _ := by ring
  have hlt : p * (b % 4) + r < 4 * p := by
    have : p * (b % 4) ≤ p * 3 := Nat.mul_le_mul_left p (by omega)
    linarith
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## Pairing and the fibre count -/

variable {p : ℕ} [hp : Fact p.Prime]

lemma sq_mod_reflect (n : ℕ) (hn : n ≤ p) : (p - n) ^ 2 % p = n ^ 2 % p := by
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast [Nat.cast_sub hn]
  rw [ZMod.natCast_self]; ring

/-- **Pairing.** `2 ∑_{n=1}^{p-1} G(n mod 2, n² mod p) = ∑_{n=1}^{p-1} (G(0, n² mod p) + G(1, n² mod p))`. -/
lemma pair_sum (hp2 : p ≠ 2) (G : ℕ → ℕ → ℤ) :
    2 * ∑ n ∈ Icc 1 (p - 1), G (n % 2) (n ^ 2 % p) =
      ∑ n ∈ Icc 1 (p - 1), (G 0 (n ^ 2 % p) + G 1 (n ^ 2 % p)) := by
  have hpo := prime_odd hp2
  have hr := sum_reflect p (fun n => G (n % 2) (n ^ 2 % p))
  have hc : ∀ n ∈ Icc 1 (p - 1), G ((p - n) % 2) ((p - n) ^ 2 % p) = G (1 - n % 2) (n ^ 2 % p) := by
    intro n hn; simp only [mem_Icc] at hn
    rw [sq_mod_reflect n (by omega)]; congr 1; omega
  rw [sum_congr rfl hc] at hr
  rw [two_mul]; nth_rewrite 2 [← hr]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp [add_comm]

local notation "χ" => quadraticChar (ZMod p)

/-- **The fibre count.** `∑_{n=1}^{p-1} F(n² mod p) = ∑_{a=1}^{p-1} ((a/p) + 1) F(a)`. -/
lemma fibre_sum (hp2 : p ≠ 2) (F : ℕ → ℤ) :
    ∑ n ∈ Icc 1 (p - 1), F (n ^ 2 % p) = ∑ a ∈ Icc 1 (p - 1), (leg p a + 1) * F a := by
  have h := AlternatingQuadratic.sum_sq_fibre hp2 (fun y => if y = 0 then 0 else F y.val)
  rw [AlternatingQuadratic.sum_zmod, AlternatingQuadratic.sum_zmod] at h
  have hr : range p = insert 0 (Icc 1 (p - 1)) := by
    have := hp.out.pos
    ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp), sum_insert (by simp)] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_true, mul_zero,
    zero_add] at h
  have hl : ∀ n ∈ Icc 1 (p - 1), (if ((n : ZMod p) ^ 2 = 0) then (0 : ℤ) else F ((n : ZMod p) ^ 2).val) =
      F (n ^ 2 % p) := by
    intro n hn; simp only [mem_Icc] at hn
    have hn0 : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    rw [ite_eq_right (pow_ne_zero 2 hn0), ← Nat.cast_pow, ZMod.val_natCast]
  have hrt : ∀ a ∈ Icc 1 (p - 1), (χ (a : ZMod p) + 1) * (if (a : ZMod p) = 0 then (0 : ℤ) else F (a : ZMod p).val)
      = (leg p a + 1) * F a := by
    intro a ha; simp only [mem_Icc] at ha
    have ha0 : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    rw [ite_eq_right ha0, ZMod.val_cast_of_lt (by omega)]; rfl
  rw [sum_congr rfl hl, sum_congr rfl hrt] at h
  exact h

/-! ## The class decomposition -/

/-- **Class decomposition.** For `φ : ℕ → ℤ`, with `K = (p-1)/2`, `c = (-1/p)`, `ε = (2/p)`:
`∑_{a=1}^{p-1} ((a/p) + 1) φ(a mod 4)` is a fixed combination of `H`, `κ`, `K` and `⌊K/2⌋`. -/
theorem class_sum (hp2 : p ≠ 2) (φ : ℕ → ℤ) :
    ∑ a ∈ Icc 1 (p - 1), (leg p a + 1) * φ (a % 4) =
      (χ 2 * φ 2 + χ (-1) * χ 2 * φ ((p + 2) % 4)) * half p
      + (φ 2 + φ ((p + 2) % 4)) * ((p - 1) / 2 : ℕ)
      + (χ 2 * φ 0 + χ (-1) * χ 2 * φ (p % 4) - χ 2 * φ 2 - χ (-1) * χ 2 * φ ((p + 2) % 4)) * (χ 2 * kappa p)
      + (φ 0 + φ (p % 4) - φ 2 - φ ((p + 2) % 4)) * ((p - 1) / 2 / 2 : ℕ) := by
  have hpo := prime_odd hp2
  set K := (p - 1) / 2
  rw [split_parity hpo]
  set A0 := χ 2 * φ 0 + χ (-1) * χ 2 * φ (p % 4)
  set A1 := χ 2 * φ 2 + χ (-1) * χ 2 * φ ((p + 2) % 4)
  set B0 := φ 0 + φ (p % 4)
  set B1 := φ 2 + φ ((p + 2) % 4)
  have hterm : ∀ t ∈ Icc 1 K, (leg p (2 * t) + 1) * φ (2 * t % 4) + (leg p (p - 2 * t) + 1) * φ ((p - 2 * t) % 4)
      = (A1 * leg p t + B1) + (if t % 2 = 0 then (A0 - A1) * leg p t + (B0 - B1) else 0) := by
    intro t ht; simp only [mem_Icc] at ht
    unfold leg; rw [char_two_mul, char_sub_two_mul χ t (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h, show 2 * t % 4 = 0 by omega, show (p - 2 * t) % 4 = p % 4 by omega]; ring
    · rw [ite_eq_right (by omega), show 2 * t % 4 = 2 by omega, show (p - 2 * t) % 4 = (p + 2) % 4 by omega]; ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc,
    sum_even_part K (fun t => (A0 - A1) * leg p t + (B0 - B1)), sum_add_distrib, ← mul_sum, sum_const,
    Nat.card_Icc]
  have hk : ∑ s ∈ Icc 1 (K / 2), leg p (2 * s) = χ 2 * kappa p := by
    unfold kappa; rw [mul_sum, half_div_two]
    exact sum_congr rfl fun s _ => by unfold leg; rw [char_two_mul]
  rw [hk]
  simp only [nsmul_eq_mul, Nat.add_sub_cancel, half]
  push_cast; ring

/-- The class decomposition with `(2/p)² = 1` used. -/
theorem class_sum' (hp2 : p ≠ 2) (φ : ℕ → ℤ) :
    ∑ a ∈ Icc 1 (p - 1), (leg p a + 1) * φ (a % 4) =
      (χ 2 * φ 2 + χ (-1) * χ 2 * φ ((p + 2) % 4)) * half p
      + (φ 2 + φ ((p + 2) % 4)) * ((p - 1) / 2 : ℕ)
      + (φ 0 + χ (-1) * φ (p % 4) - φ 2 - χ (-1) * φ ((p + 2) % 4)) * kappa p
      + (φ 0 + φ (p % 4) - φ 2 - φ ((p + 2) % 4)) * ((p - 1) / 2 / 2 : ℕ) := by
  rw [class_sum hp2]
  linear_combination ((φ 0 + χ (-1) * φ (p % 4) - φ 2 - χ (-1) * φ ((p + 2) % 4)) * kappa p) *
    chi_two_sq (p := p) hp2

/-! ## The counts -/

/-- The indicator of `p (e - r) ≡ j (mod 4)`. -/
def ind (p j e r : ℕ) : ℤ := if (p : ZMod 4) * ((e : ZMod 4) - (r : ZMod 4)) = (j : ZMod 4) then 1 else 0

lemma ind_mod (p j e r : ℕ) : ind p j e r = ind (p % 4) j e (r % 4) := by
  unfold ind; rw [ZMod.natCast_mod, ZMod.natCast_mod]

/-- `ind` as arithmetic in `ℕ`. -/
lemma ind_eval (p j e r : ℕ) : ind p j e r = if p % 4 * (e + 4 - r % 4) % 4 = j % 4 then 1 else 0 := by
  unfold ind
  have hc : ((p % 4 * (e + 4 - r % 4) : ℕ) : ZMod 4) = (p : ZMod 4) * ((e : ZMod 4) - (r : ZMod 4)) := by
    have hr : r % 4 ≤ e + 4 := by have := Nat.mod_lt r (show 0 < 4 by norm_num); omega
    rw [Nat.cast_mul, Nat.cast_sub hr, ZMod.natCast_mod, ZMod.natCast_mod]
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl]; ring
  have key : (p : ZMod 4) * ((e : ZMod 4) - (r : ZMod 4)) = (j : ZMod 4) ↔ p % 4 * (e + 4 - r % 4) % 4 = j % 4 := by
    rw [← hc, ZMod.natCast_eq_natCast_iff']
  exact if_congr key rfl rfl

lemma two_m (hp2 : p ≠ 2) (j : ℕ) (hj : j < 4) :
    2 * (m p j : ℤ) = ∑ a ∈ Icc 1 (p - 1), (leg p a + 1) * (ind p j 0 (a % 4) + ind p j 1 (a % 4)) := by
  have hpo := prime_odd hp2
  have hm : (m p j : ℤ) = ∑ n ∈ Icc 1 (p - 1), ind p j (n % 2) (n ^ 2 % p) := by
    unfold m; rw [card_filter]; push_cast
    refine sum_congr rfl fun n _ => ?_
    unfold ind
    rw [← sq_zmod_four, ← collapse hpo]
    have : n ^ 2 / p % 4 = j ↔ ((n ^ 2 / p : ℕ) : ZMod 4) = (j : ZMod 4) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj]
    simp only [this]
  rw [hm, pair_sum hp2, fibre_sum hp2 (fun r => ind p j 0 r + ind p j 1 r)]
  refine sum_congr rfl fun a _ => ?_
  rw [ind_mod p j 0 a, ind_mod p j 1 a, ind_mod p j 0 (a % 4), ind_mod p j 1 (a % 4), Nat.mod_mod]

/-- The value of `2 m_j` as given by the class decomposition. -/
lemma two_m_eq (hp2 : p ≠ 2) (j : ℕ) (hj : j < 4) :
    2 * (m p j : ℤ) =
      (χ 2 * (ind p j 0 2 + ind p j 1 2) + χ (-1) * χ 2 * (ind p j 0 ((p + 2) % 4) + ind p j 1 ((p + 2) % 4)))
        * half p
      + ((ind p j 0 2 + ind p j 1 2) + (ind p j 0 ((p + 2) % 4) + ind p j 1 ((p + 2) % 4))) * ((p - 1) / 2 : ℕ)
      + ((ind p j 0 0 + ind p j 1 0) + χ (-1) * (ind p j 0 (p % 4) + ind p j 1 (p % 4))
          - (ind p j 0 2 + ind p j 1 2) - χ (-1) * (ind p j 0 ((p + 2) % 4) + ind p j 1 ((p + 2) % 4))) * kappa p
      + ((ind p j 0 0 + ind p j 1 0) + (ind p j 0 (p % 4) + ind p j 1 (p % 4))
          - (ind p j 0 2 + ind p j 1 2) - (ind p j 0 ((p + 2) % 4) + ind p j 1 ((p + 2) % 4)))
          * ((p - 1) / 2 / 2 : ℕ) := by
  rw [two_m hp2 j hj, class_sum' hp2 (fun k => ind p j 0 k + ind p j 1 k)]

omit hp in
lemma K_two (h1 : p % 4 = 1) : (((p - 1) / 2 / 2 : ℕ) : ℤ) * 2 = ((p - 1) / 2 : ℕ) := by
  have : (p - 1) / 2 / 2 * 2 = (p - 1) / 2 := by omega
  exact_mod_cast this

omit hp in
lemma K_two' (h3 : p % 4 = 3) : (((p - 1) / 2 / 2 : ℕ) : ℤ) * 2 + 1 = ((p - 1) / 2 : ℕ) := by
  have : (p - 1) / 2 / 2 * 2 + 1 = (p - 1) / 2 := by omega
  exact_mod_cast this

/-- **The counts for `p ≡ 1 (mod 4)`.** With `K = (p-1)/2`: `2m₀ = K + 2κ`, `2m₂ = K - 2κ`, `2m₁ = 2m₃ = K`. -/
theorem counts_one (h1 : p % 4 = 1) :
    2 * (m p 0 : ℤ) = ((p - 1) / 2 : ℕ) + 2 * kappa p ∧ 2 * (m p 2 : ℤ) = ((p - 1) / 2 : ℕ) - 2 * kappa p ∧
    2 * (m p 1 : ℤ) = ((p - 1) / 2 : ℕ) ∧ 2 * (m p 3 : ℤ) = ((p - 1) / 2 : ℕ) := by
  have hp2 : p ≠ 2 := by omega
  have hH := half_eq_zero h1
  have hc := chi_neg_one_of_one h1
  have hK := K_two (p := p) h1
  have hp4 : (p + 2) % 4 = 3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [two_m_eq hp2 _ (by norm_num)]
    simp only [ind_eval, h1, hp4, hH, hc]
    generalize (((p - 1) / 2 / 2 : ℕ) : ℤ) = K2 at hK ⊢
    generalize (((p - 1) / 2 : ℕ) : ℤ) = K at hK ⊢
    norm_num <;> linarith

/-- **The counts for `p ≡ 3 (mod 4)`.** With `K = (p-1)/2`: `2m₀ = K + H`, `2m₂ = K - H`, `2m₁ = K + 1`,
`2m₃ = K - 1`. -/
theorem counts_three (h3 : p % 4 = 3) :
    2 * (m p 0 : ℤ) = ((p - 1) / 2 : ℕ) + half p ∧ 2 * (m p 2 : ℤ) = ((p - 1) / 2 : ℕ) - half p ∧
    2 * (m p 1 : ℤ) = ((p - 1) / 2 : ℕ) + 1 ∧ 2 * (m p 3 : ℤ) = ((p - 1) / 2 : ℕ) - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hk := two_kappa h3
  have hc := chi_neg_one_of_three h3
  have hK := K_two' (p := p) h3
  have hp4 : (p + 2) % 4 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [two_m_eq hp2 _ (by norm_num)]
    simp only [ind_eval, h3, hp4, hc]
    generalize (((p - 1) / 2 / 2 : ℕ) : ℤ) = K2 at hK ⊢
    generalize (((p - 1) / 2 : ℕ) : ℤ) = K at hK ⊢
    generalize χ 2 = x at hk ⊢
    norm_num <;> linarith

end BandIndex
