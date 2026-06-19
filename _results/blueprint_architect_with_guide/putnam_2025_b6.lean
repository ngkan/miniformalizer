import Mathlib
import Architect

set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option relaxedAutoImplicit false
set_option autoImplicit false

set_option pp.fullNames true
set_option pp.structureInstances true
set_option pp.instanceTypes true
set_option pp.coercions.types true
set_option pp.funBinderTypes true
set_option pp.letVarTypes true
set_option pp.piBinderTypes true
set_option pp.numericTypes true
set_option pp.mvars.withType true
set_option pp.deepTerms true
set_option pp.maxSteps 10000

set_option maxHeartbeats 400000

open Real
open Filter
open Set

@[blueprint (statement :=                                                                                                                                             )]
noncomputable abbrev putnam_2025_b6_solution : ℝ := 1/4

@[blueprint (statement :=                                                                                                    )]
def b_seq (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => r * (b_seq r k)^2 + 1

@[blueprint (statement :=                                               )]
lemma b_seq_pos (r : ℝ) (hrpos : r > 0) (k : ℕ) : 0 < b_seq r k := by
  induction' k with k ih
  · rw [b_seq]
    norm_num
  · rw [b_seq]
    have hsq : 0 ≤ (b_seq r k)^2 := pow_two_nonneg _
    have hprod : 0 ≤ r * (b_seq r k)^2 := mul_nonneg (le_of_lt hrpos) hsq
    nlinarith

@[blueprint (statement :=                                               )]
lemma b_seq_ge_one (r : ℝ) (hrpos : r > 0) (k : ℕ) : 1 ≤ b_seq r k := by
  induction k with
  | zero =>
      simp [b_seq]
  | succ k ih =>
      rw [b_seq]
      have hsq_nonneg : 0 ≤ (b_seq r k)^2 := pow_two_nonneg _
      have hprod_nonneg : 0 ≤ r * (b_seq r k)^2 := mul_nonneg (by linarith) hsq_nonneg
      linarith

@[blueprint (statement :=                                                                                          )]
lemma b_seq_diff_eq (r : ℝ) (hr : r > 1/4) (k : ℕ) : b_seq r (k+1) - b_seq r k = (r - 1/4) * (b_seq r k)^2 + ((b_seq r k)/2 - 1)^2 := by
  have hb : b_seq r (k+1) = r * (b_seq r k)^2 + 1 := by simp [b_seq]
  rw [hb]
  ring

@[blueprint (statement :=                                               )]
lemma b_seq_growth (r : ℝ) (hr : r > 1/4) (k : ℕ) : b_seq r (k+1) ≥ b_seq r k + (r - 1/4) := by
  have hb_nonneg : ∀ n : ℕ, b_seq r n ≥ 1 := by
    intro n
    induction' n with m ih
    · unfold b_seq; norm_num
    · unfold b_seq
      nlinarith [sq_nonneg (b_seq r m), ih]
  have h_sq_ge_one : (b_seq r k)^2 ≥ 1 := by
    have h := hb_nonneg k
    nlinarith
  have h_eq := b_seq_diff_eq r hr k
  have h_diff_ge : b_seq r (k+1) - b_seq r k ≥ r - 1/4 := by
    have h_sq_nonneg : ((b_seq r k)/2 - 1)^2 ≥ 0 := sq_nonneg _
    have h_mul_ge : (r - 1/4) * (b_seq r k)^2 ≥ r - 1/4 := by
      nlinarith
    nlinarith
  linarith

@[blueprint (statement :=                                           )]
lemma b_seq_linear (r : ℝ) (hr : r > 1/4) (k : ℕ) : 1 + (k : ℝ)*(r - 1/4) ≤ b_seq r k := by
  induction k with
  | zero =>
      simp [b_seq]
  | succ k ih =>
      have h_growth : b_seq r (k + 1) ≥ b_seq r k + (r - 1/4) := b_seq_growth r hr k
      have h_k_succ : 1 + ((k.succ : ℕ) : ℝ)*(r - 1/4) = (1 + (k : ℝ)*(r - 1/4)) + (r - 1/4) := by
        push_cast
        ring
      rw [h_k_succ]
      linarith [ih, h_growth]

@[blueprint (statement :=                                                         )]
lemma b_seq_unbounded (r : ℝ) (hr : r > 1/4) (M : ℝ) : ∃ k, M < b_seq r k := by
  have hpos : r - 1/4 > 0 := by linarith
  have h_arch := exists_nat_gt ((M - 1) / (r - 1/4))
  rcases h_arch with ⟨k, hk⟩
  use k
  have hk_mul : (k : ℝ) * (r - 1/4) > M - 1 := by
    exact (div_lt_iff₀ hpos).mp hk
  have h_ineq : 1 + (k : ℝ) * (r - 1/4) > M := by
    linarith
  have h_linear : 1 + (k : ℝ) * (r - 1/4) ≤ b_seq r k := b_seq_linear r hr k
  linarith

@[blueprint (statement :=                                                                  )]
lemma ge_one_of_pos_nat (m : ℕ) (hm : 0 < m) : (1 : ℝ) ≤ (m : ℝ) := by
  have hm' : 1 ≤ m := Nat.one_le_of_lt hm
  exact_mod_cast hm'

@[blueprint (statement :=                                             )]
lemma rpow_ge_one (x : ℝ) (r : ℝ) (hx : 1 ≤ x) (hr : 0 ≤ r) : 1 ≤ x ^ r := by
  calc
    (1 : ℝ) = (1 : ℝ) ^ r := by simpa using (Real.one_rpow r).symm
    _ ≤ x ^ r := Real.rpow_le_rpow (by norm_num) hx hr

@[blueprint
  (statement :=                                                                                                                  )]
lemma g_ge_n (r : ℝ) (g : ℕ → ℕ) (hrpos : r > 0) (hpos : ∀ n : ℕ, 0 < n → 0 < g n) (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) (n : ℕ) (hn : 0 < n) : (n : ℝ) ≤ (g n : ℝ) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  refine Nat.le_induction ?base ?succ n hn1
  ·
    have hg1 : 0 < g 1 := hpos 1 (by decide : 0 < 1)
    simpa using ge_one_of_pos_nat (g 1) hg1
  ·
    intro k hk1 IH
    have hkpos : 0 < k := by
      exact Nat.lt_of_lt_of_le (by decide : 0 < 1) hk1
    have hpos_gk : 0 < g k := hpos k hkpos
    have hpos_ggk : 0 < g (g k) := hpos (g k) hpos_gk
    have h_one_le_ggk : (1 : ℝ) ≤ (g (g k) : ℝ) := ge_one_of_pos_nat (g (g k)) hpos_ggk
    have hr_nonneg : 0 ≤ r := le_of_lt hrpos
    have h_rpow_ge_one : 1 ≤ ((g (g k) : ℝ) ^ r) := rpow_ge_one (g (g k) : ℝ) r h_one_le_ggk hr_nonneg
    have hineq_k : ((g (g k) : ℝ) ^ r) ≤ (g (k+1) : ℝ) - (g k : ℝ) := hineq k hkpos
    have h_sub_ge_one : 1 ≤ (g (k+1) : ℝ) - (g k : ℝ) := le_trans h_rpow_ge_one hineq_k
    have h_add : (g k : ℝ) + 1 ≤ (g (k+1) : ℝ) := by
      linarith
    have h_sum : (k : ℝ) + 1 ≤ (g k : ℝ) + 1 := add_le_add_left IH 1
    have h_total : (k : ℝ) + 1 ≤ (g (k+1) : ℝ) := le_trans h_sum h_add
    simpa [Nat.cast_succ] using h_total

@[blueprint (statement :=                                                                 )]
lemma sub_pow_sub_le (x p : ℝ) (hx : 1 ≤ x) (hp : 1 ≤ p) : x^p - (x-1)^p ≤ p * x^(p-1) := by
  by_cases hx1 : x = 1
  · subst x
    have h0 : (0:ℝ)^p = 0 := Real.zero_rpow (by linarith : p ≠ 0)
    have h1 : (1:ℝ)^(p-1) = 1 := Real.one_rpow (p-1)
    simp [h0, h1, hp]
  · have hx_gt_one : 1 < x := lt_of_le_of_ne hx (Ne.symm hx1)
    set a := x-1 with ha
    set b := x with hb
    have ha_pos : 0 < a := by
      simp [a]
      linarith
    have hab : a < b := by
      dsimp [a, b]
      linarith
    have h_cont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc a b) := by
      refine (Continuous.rpow continuous_id continuous_const ?_).continuousOn
      intro t
      right
      linarith [hp]
    have h_diff : DifferentiableOn ℝ (fun t : ℝ => t ^ p) (Set.Ioo a b) := by
      intro t ht
      have htpos : 0 < t := by
        rcases ht with ⟨ht1, ht2⟩
        linarith
      have hderiv : HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p-1)) t :=
        hasDerivAt_rpow_const (Or.inl htpos.ne')
      exact hderiv.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ p) hab h_cont h_diff
    have hc_pos : 0 < c := by
      rcases hc with ⟨hc1, hc2⟩
      linarith
    have hderiv_c : HasDerivAt (fun t : ℝ => t ^ p) (p * c ^ (p-1)) c :=
      hasDerivAt_rpow_const (Or.inl hc_pos.ne')
    have h_deriv_eq : deriv (fun t : ℝ => t ^ p) c = p * c ^ (p-1) :=
      hderiv_c.deriv
    rw [h_deriv_eq] at hc_eq
    have h_sub : b - a = 1 := by
      dsimp [a, b]
      ring
    rw [h_sub, div_one] at hc_eq
    have hc_le_x : c ≤ x := by
      rcases hc with ⟨hc1, hc2⟩
      linarith
    have h_nonneg_c : 0 ≤ c := le_of_lt hc_pos
    have h_nonneg_x : 0 ≤ x := by linarith
    have hp_sub_nonneg : 0 ≤ p - 1 := by linarith
    have h_pow_le : c ^ (p-1) ≤ x ^ (p-1) :=
      Real.rpow_le_rpow h_nonneg_c hc_le_x hp_sub_nonneg
    have hp_nonneg : 0 ≤ p := by linarith
    calc
      x^p - (x-1)^p = p * c ^ (p-1) := by linarith
      _ ≤ p * x ^ (p-1) := mul_le_mul_of_nonneg_left h_pow_le hp_nonneg

@[blueprint
  (statement :=                                                             )]
lemma g_increasing (r : ℝ) (g : ℕ → ℕ) (hrpos : r > 0) (hpos : ∀ n : ℕ, 0 < n → 0 < g n) (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) : ∀ n : ℕ, 0 < n → g n < g (n+1) := by
  intro n hn
  have hpos_gn : 0 < g n := hpos n hn
  have hpos_ggn : 0 < g (g n) := hpos (g n) hpos_gn
  have hge1 : (1 : ℝ) ≤ (g (g n) : ℝ) := ge_one_of_pos_nat (g (g n)) hpos_ggn
  have h_rpow_ge1 : 1 ≤ ((g (g n) : ℝ) ^ r) := rpow_ge_one _ _ hge1 hrpos.le
  have h_ineq : ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ) := hineq n hn
  have h_sum : (1 : ℝ) ≤ (g (n+1) : ℝ) - (g n : ℝ) := le_trans h_rpow_ge1 h_ineq
  have h_lt_real : (g n : ℝ) < (g (n+1) : ℝ) := by
    linarith
  exact_mod_cast h_lt_real

@[blueprint
  (statement :=                                                  )]
lemma g_ge_n_plus_two (r : ℝ) (g : ℕ → ℕ) (hrpos : r > 0) (hpos : ∀ n : ℕ, 0 < n → 0 < g n) (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n+2 : ℝ) ≤ (g n : ℝ) := by

  have h_add_three_le {a b : ℕ} (h : (b : ℝ) + 2 < (a : ℝ)) : b + 3 ≤ a := by
    by_contra! hle
    have hle' : a ≤ b + 2 := by omega
    have hcast : (a : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast hle'
    linarith

  have h_exists_N0 : ∃ N0 : ℕ, (2 : ℝ) < (N0 : ℝ) ^ r := by
    have hpos_pow : 0 < (2 : ℝ) ^ (r⁻¹) := by
      refine Real.rpow_pos_of_pos (by norm_num) _
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 : ℝ) ^ (r⁻¹))
    use N0
    have hN0' : ((2 : ℝ) ^ (r⁻¹)) ^ r < (N0 : ℝ) ^ r := by
      refine Real.rpow_lt_rpow (by positivity) hN0 hrpos
    have hleft : ((2 : ℝ) ^ (r⁻¹)) ^ r = (2 : ℝ) := by
      calc
        ((2 : ℝ) ^ (r⁻¹)) ^ r = (2 : ℝ) ^ ((r⁻¹) * r) := by
          rw [Real.rpow_mul (show (0 : ℝ) ≤ 2 from by norm_num) (r⁻¹) r]
        _ = (2 : ℝ) ^ (1 : ℝ) := by
          rw [show (r⁻¹ * r : ℝ) = 1 by field_simp [hrpos.ne.symm]]
        _ = (2 : ℝ) := by rw [Real.rpow_one]
    linarith
  obtain ⟨N0, hN0pow⟩ := h_exists_N0

  let N0' := max N0 1
  have hN0'_pow_gt_two : (2 : ℝ) < (N0' : ℝ) ^ r := by
    have hN0'ge : (N0 : ℝ) ≤ (N0' : ℝ) := by exact_mod_cast le_max_left _ _
    have h_nonneg_N0 : 0 ≤ (N0 : ℝ) := by exact_mod_cast Nat.zero_le _
    have h_r_nonneg : 0 ≤ r := by linarith
    have hpow_le : (N0 : ℝ) ^ r ≤ (N0' : ℝ) ^ r :=
      Real.rpow_le_rpow h_nonneg_N0 hN0'ge h_r_nonneg
    linarith
  have hN0'_pos : 0 < N0' := by
    have h1 : 0 < 1 := by norm_num
    exact lt_of_lt_of_le h1 (le_max_right _ _)

  have h_pow_gt_two {n : ℕ} (hn : N0' ≤ n) : (2 : ℝ) < (n : ℝ) ^ r := by
    have hn' : (N0' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h_nonneg_N0' : 0 ≤ (N0' : ℝ) := by exact_mod_cast Nat.zero_le _
    have h_r_nonneg : 0 ≤ r := by linarith
    have hpow_le : (N0' : ℝ) ^ r ≤ (n : ℝ) ^ r :=
      Real.rpow_le_rpow h_nonneg_N0' hn' h_r_nonneg
    linarith

  have gap_ineq {n : ℕ} (hn : 0 < n) : (n : ℝ) ^ r ≤ (g (n+1) : ℝ) - (g n : ℝ) := by
    have hineq' := hineq n hn
    have hpos_gn : 0 < g n := hpos n hn
    have h_gn_le_ggn : (g n : ℝ) ≤ (g (g n) : ℝ) :=
      g_ge_n r g hrpos hpos hineq (g n) hpos_gn
    have h_r_nonneg : 0 ≤ r := by linarith
    have h_pow_le : (g n : ℝ) ^ r ≤ ((g (g n) : ℝ) ^ r) := by
      refine Real.rpow_le_rpow (by exact_mod_cast Nat.zero_le _) h_gn_le_ggn h_r_nonneg
    have h_n_gn : (n : ℝ) ≤ (g n : ℝ) := g_ge_n r g hrpos hpos hineq n hn
    have h_npow_le : (n : ℝ) ^ r ≤ (g n : ℝ) ^ r := by
      refine Real.rpow_le_rpow (by exact_mod_cast Nat.zero_le _) h_n_gn h_r_nonneg
    linarith

  have h_base : ((N0' + 1 : ℕ) : ℝ) + 2 ≤ (g (N0' + 1) : ℝ) := by
    push_cast

    have h_gt : (g (N0' + 1) : ℝ) > (g N0' : ℝ) + 2 := by
      have hgap := gap_ineq hN0'_pos
      have hgt : 2 < (N0' : ℝ) ^ r := h_pow_gt_two (le_refl N0')
      linarith
    have h_int := h_add_three_le h_gt

    have hcast : (g N0' : ℝ) + 3 ≤ (g (N0' + 1) : ℝ) := by exact_mod_cast h_int
    have h_gn_ge_n : (N0' : ℝ) ≤ (g N0' : ℝ) := g_ge_n r g hrpos hpos hineq N0' hN0'_pos
    nlinarith

  have h_step : ∀ k : ℕ, N0' + 1 ≤ k → ((k : ℕ) : ℝ) + 2 ≤ (g k : ℝ) → (((k+1 : ℕ) : ℝ) + 2 ≤ (g (k+1) : ℝ)) := by
    intro k hk h_ih
    push_cast at *

    have hk_pos : 0 < k := by omega
    have hgap := gap_ineq hk_pos

    have hgt : 2 < (k : ℝ) ^ r := h_pow_gt_two (by omega : N0' ≤ k)
    have h_gt' : (g k : ℝ) + 2 < (g (k+1) : ℝ) := by
      linarith
    have h_int := h_add_three_le h_gt'

    have hcast : (g k : ℝ) + 3 ≤ (g (k+1) : ℝ) := by exact_mod_cast h_int
    nlinarith

  refine ⟨N0' + 1, λ n hn => ?_⟩
  exact Nat.le_induction h_base h_step n hn

@[blueprint
  (statement :=                                                                      )]
lemma g_succ_sq_le (r : ℝ) (g : ℕ → ℕ) (hrpos : r > 0) (hpos : ∀ n : ℕ, 0 < n → 0 < g n) (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((g (n+2) : ℝ) ^ r) ≤ (g (n+1) : ℝ) := by
  obtain ⟨N, hN⟩ := g_ge_n_plus_two r g hrpos hpos hineq
  use max N 1
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have h1n : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := by omega
  have h_real : (n+2 : ℝ) ≤ (g n : ℝ) := hN n hnN
  have h_nat_le : (n+2 : ℕ) ≤ g n := by exact_mod_cast h_real
  have h_g_ineq : g (n+2) ≤ g (g n) := by
    have h_base : g (n+2) ≤ g (n+2) := le_rfl
    refine Nat.le_induction (m := n+2) (P := fun k hk => g (n+2) ≤ g k) h_base ?_ (g n) h_nat_le
    intro k hk hle
    have hkpos : 0 < k := by
      have hn2pos : 0 < n+2 := by omega
      exact lt_of_lt_of_le hn2pos hk
    have hstep : g k < g (k+1) := g_increasing r g hrpos hpos hineq k hkpos
    exact le_trans hle (hstep.le)
  have h_g_ineq_real : (g (n+2) : ℝ) ≤ (g (g n) : ℝ) := by exact_mod_cast h_g_ineq
  have h_rpow_ineq : ((g (n+2) : ℝ) ^ r) ≤ ((g (g n) : ℝ) ^ r) := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) h_g_ineq_real hrpos.le
  have h_hineq := hineq n hn_pos
  have h_sub_le : (g (n+1) : ℝ) - (g n : ℝ) ≤ (g (n+1) : ℝ) := by
    have h_nonneg : 0 ≤ (g n : ℝ) := Nat.cast_nonneg _
    linarith
  have h_final : ((g (n+2) : ℝ) ^ r) ≤ (g (n+1) : ℝ) := by
    linarith
  exact h_final

@[blueprint
  (statement :=                                                                                                                                                        )]
lemma exists_c_seq_succ (r : ℝ) (g : ℕ → ℕ) (hr : r > 1/4) (hpos : ∀ n : ℕ, 0 < n → 0 < g n) (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) (k : ℕ) (c : ℝ) (hc_pos : 0 < c) (hc_le_one : c ≤ 1) (h_bound : ∀ n : ℕ, 0 < n → c * ((n : ℝ) ^ (b_seq r k)) ≤ (g n : ℝ)) :
  ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ ∀ n : ℕ, 0 < n → c' * ((n : ℝ) ^ (b_seq r (k+1))) ≤ (g n : ℝ) := by
  have hrpos : 0 < r := by linarith
  have hb_pos : 0 < b_seq r k := b_seq_pos r hrpos k
  have hb_ge_one : 1 ≤ b_seq r k := b_seq_ge_one r hrpos k
  have hB_pos : 0 < b_seq r (k+1) := b_seq_pos r hrpos (k+1)
  have hB_ge_one : 1 ≤ b_seq r (k+1) := b_seq_ge_one r hrpos (k+1)
  set b := b_seq r k with hb_def
  set B := b_seq r (k+1) with hB_def
  have hB_expr : B = r * b^2 + 1 := by
    dsimp [B, b, b_seq]
  have h_exp_diff : B - 1 = r * b^2 := by
    linarith

  set C := c^r * c^(r*b) with hC_def
  have hC_pos'' : 0 < C := by
    rw [hC_def]
    have h1 : 0 < c^r := Real.rpow_pos_of_pos hc_pos r
    have h2 : 0 < c^(r*b) := Real.rpow_pos_of_pos hc_pos (r*b)
    exact mul_pos h1 h2
  have hC_nonneg : 0 ≤ C := hC_pos''.le
  have hC_le_one : C ≤ 1 := by
    have hcr_le_one : c^r ≤ 1 := by
      have hc_nonneg : 0 ≤ c := hc_pos.le
      have hr_nonneg : 0 ≤ r := by linarith
      have h := Real.rpow_le_rpow hc_nonneg hc_le_one hr_nonneg
      simpa [Real.one_rpow] using h
    have hcrb_le_one : c^(r*b) ≤ 1 := by
      have hc_nonneg : 0 ≤ c := hc_pos.le
      have h_rb_nonneg : 0 ≤ r*b := by positivity
      have h := Real.rpow_le_rpow hc_nonneg hc_le_one h_rb_nonneg
      simpa [Real.one_rpow] using h
    calc
      C = c^r * c^(r*b) := rfl
      _ ≤ 1 * 1 := mul_le_mul hcr_le_one hcrb_le_one (by positivity) (by positivity)
      _ = 1 := by simp

  set M := B * (2:ℝ)^(r*b^2) with hM_def
  have hM_pos : 0 < M := by
    rw [hM_def]
    positivity
  have hM_nonneg : 0 ≤ M := hM_pos.le
  have hM_ge_one : 1 ≤ M := by
    have hB_ge_one' : 1 ≤ B := hB_ge_one
    have h2pow_ge_one : 1 ≤ (2:ℝ)^(r*b^2) := by
      have h_exp_nonneg : 0 ≤ r*b^2 := by positivity
      exact Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) h_exp_nonneg
    calc
      1 = 1 * 1 := by simp
      _ ≤ B * (2:ℝ)^(r*b^2) := mul_le_mul hB_ge_one' h2pow_ge_one (by positivity) (by positivity)
      _ = M := rfl
  have h_div_le_one : C / M ≤ 1 := by
    rw [div_le_one hM_pos]
    exact le_trans hC_le_one hM_ge_one

  set c' := min (C / M) ((g 1 : ℝ)) with hc'_def
  have hc'_pos : 0 < c' := by
    rw [hc'_def]
    have hdiv_pos : 0 < C / M := div_pos hC_pos'' hM_pos
    have hg1_pos : 0 < (g 1 : ℝ) := by exact_mod_cast hpos 1 (by norm_num)
    exact lt_min hdiv_pos hg1_pos
  have hc'_le_one : c' ≤ 1 := by
    rw [hc'_def]
    exact le_trans (min_le_left _ _) h_div_le_one
  have h_c'_M_le_C : c' * M ≤ C := by
    have h_min_le : min (C / M) ((g 1 : ℝ)) ≤ C / M := min_le_left _ _
    calc
      c' * M = (min (C / M) ((g 1 : ℝ))) * M := rfl
      _ ≤ (C / M) * M := mul_le_mul_of_nonneg_right h_min_le hM_nonneg
      _ = C := by field_simp [hM_pos.ne.symm]

  have h_pow_diff_bound (n : ℕ) (hn : 0 < n) : ((n+1 : ℝ)^B - (n : ℝ)^B) ≤ M * ((n : ℝ)^(r*b^2)) := by
    have hx : 1 ≤ (n+1 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hp : 1 ≤ B := hB_ge_one
    have htemp := sub_pow_sub_le (n+1 : ℝ) B hx hp

    have htemp' : ((n+1 : ℝ)^B - (n : ℝ)^B) ≤ B * ((n+1 : ℝ)^(B-1)) := by
      simpa [add_sub_cancel_right] using htemp
    have h_sub' : ((n+1 : ℝ)^B - (n : ℝ)^B) ≤ B * ((n+1 : ℝ)^(r*b^2)) := by
      simpa [h_exp_diff] using htemp'
    have h_nonneg_exp : 0 ≤ r*b^2 := by positivity
    have h_base_bound : (n+1 : ℝ) ≤ 2 * (n : ℝ) := by
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h_rpow_le : ((n+1 : ℝ)^(r*b^2)) ≤ ((2:ℝ)*(n:ℝ))^(r*b^2) :=
      Real.rpow_le_rpow (by positivity) h_base_bound h_nonneg_exp
    have h_mul : ((2:ℝ)*(n:ℝ))^(r*b^2) = (2:ℝ)^(r*b^2) * (n:ℝ)^(r*b^2) := by
      exact Real.mul_rpow (by positivity) (by positivity)
    calc
      ((n+1 : ℝ)^B - (n : ℝ)^B) ≤ B * ((n+1 : ℝ)^(r*b^2)) := h_sub'
      _ ≤ B * (((2:ℝ)*(n:ℝ))^(r*b^2)) := by
        exact mul_le_mul_of_nonneg_left h_rpow_le (by linarith : 0 ≤ B)
      _ = B * ((2:ℝ)^(r*b^2) * (n:ℝ)^(r*b^2)) := by rw [h_mul]
      _ = (B * (2:ℝ)^(r*b^2)) * (n:ℝ)^(r*b^2) := by ring
      _ = M * ((n : ℝ)^(r*b^2)) := by rw [hM_def]

  have h_diff_lower (n : ℕ) (hn : 0 < n) : C * ((n : ℝ)^(r*b^2)) ≤ (g (n+1) : ℝ) - (g n : ℝ) := by
    have hgpos : 0 < g n := hpos n hn
    have hineq_n := hineq n hn

    have h_bound_gn : c * (((g n : ℕ) : ℝ) ^ b) ≤ (g (g n) : ℝ) := h_bound (g n) hgpos
    have h_gn_nonneg : 0 ≤ (g n : ℝ) := by exact mod_cast hgpos.le
    have h_base_left_nonneg : 0 ≤ c * (((g n : ℕ) : ℝ) ^ b) := by positivity

    have h_pow_ineq : (c * (((g n : ℕ) : ℝ) ^ b))^r ≤ ((g (g n) : ℝ)^r) :=
      Real.rpow_le_rpow h_base_left_nonneg h_bound_gn (by linarith : 0 ≤ r)

    have h_left_eq : (c * (((g n : ℕ) : ℝ) ^ b))^r = c^r * (((g n : ℕ) : ℝ) ^ (r*b)) := by
      calc
        (c * (((g n : ℕ) : ℝ) ^ b))^r = c^r * ((((g n : ℕ) : ℝ) ^ b)^r) := by rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = c^r * (((g n : ℕ) : ℝ) ^ (b*r)) := by rw [Real.rpow_mul h_gn_nonneg b r]
        _ = c^r * (((g n : ℕ) : ℝ) ^ (r*b)) := by rw [mul_comm b r]

    have h_diff_ineq : c^r * (((g n : ℕ) : ℝ) ^ (r*b)) ≤ (g (n+1) : ℝ) - (g n : ℝ) := by
      linarith

    have h_bound_n : c * ((n : ℝ)^b) ≤ (g n : ℝ) := h_bound n hn
    have h_n_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast hn.le
    have h_gn_pow_ineq : ((g n : ℝ)^(r*b)) ≥ (c * ((n : ℝ)^b))^(r*b) :=
      Real.rpow_le_rpow (by positivity) h_bound_n (by positivity : 0 ≤ r*b)

    have h_right_eq : (c * ((n : ℝ)^b))^(r*b) = c^(r*b) * ((n : ℝ)^(r*b^2)) := by
      calc
        (c * ((n : ℝ)^b))^(r*b) = c^(r*b) * (((n : ℝ)^b)^(r*b)) := by rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = c^(r*b) * ((n : ℝ)^(b*(r*b))) := by rw [Real.rpow_mul h_n_nonneg b (r*b)]
        _ = c^(r*b) * ((n : ℝ)^(r*b^2)) := by
          have h_exp_eq : b*(r*b) = r*b^2 := by ring
          rw [h_exp_eq]
    have h_intermediate : c^(r*b) * ((n : ℝ)^(r*b^2)) ≤ ((g n : ℝ)^(r*b)) := by
      calc
        c^(r*b) * ((n : ℝ)^(r*b^2)) = (c * ((n : ℝ)^b))^(r*b) := by rw [h_right_eq]
        _ ≤ ((g n : ℝ)^(r*b)) := h_gn_pow_ineq
    have h_combined : c^r * (c^(r*b) * ((n : ℝ)^(r*b^2))) ≤ (g (n+1) : ℝ) - (g n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left h_intermediate (by positivity)) h_diff_ineq

    calc
      C * ((n : ℝ)^(r*b^2)) = (c^r * c^(r*b)) * ((n : ℝ)^(r*b^2)) := rfl
      _ = c^r * (c^(r*b) * ((n : ℝ)^(r*b^2))) := by ring
      _ ≤ (g (n+1) : ℝ) - (g n : ℝ) := h_combined

  have h_main : ∀ n : ℕ, 0 < n → c' * ((n : ℝ)^B) ≤ (g n : ℝ) := by
    have h_base : c' * (((1 : ℕ) : ℝ)^B) ≤ (g 1 : ℝ) := by
      calc
        c' * (((1 : ℕ) : ℝ)^B) = c' * ((1 : ℝ)^B) := by norm_cast
        _ = c' := by simp
        _ ≤ (g 1 : ℝ) := by
          rw [hc'_def]
          exact min_le_right _ _
    have h_ind : ∀ n : ℕ, 1 ≤ n → (c' * ((n : ℝ)^B) ≤ (g n : ℝ)) → (c' * (((n+1 : ℕ) : ℝ)^B) ≤ (g (n+1 : ℕ) : ℝ)) := by
      intro n hn h_ih
      have hn_pos : 0 < n := by omega
      have h_diff_lower_n := h_diff_lower n hn_pos
      have h_pow_diff_bound_n := h_pow_diff_bound n hn_pos
      set x := (n : ℝ) with hx_def
      have hx_nonneg : 0 ≤ x := by
        rw [hx_def]
        exact mod_cast hn_pos.le
      have hx_pow_nonneg : 0 ≤ x^(r*b^2) := Real.rpow_nonneg hx_nonneg _
      have h_ineq1 : c' * ((x+1)^B - x^B) ≤ C * x^(r*b^2) := by
        calc
          c' * ((x+1)^B - x^B) ≤ c' * (M * x^(r*b^2)) :=
            mul_le_mul_of_nonneg_left h_pow_diff_bound_n (by positivity : 0 ≤ c')
          _ = (c' * M) * x^(r*b^2) := by ring
          _ ≤ C * x^(r*b^2) := mul_le_mul_of_nonneg_right h_c'_M_le_C hx_pow_nonneg
      have h_ineq2 : c' * (x+1)^B ≤ c' * x^B + C * x^(r*b^2) := by
        nlinarith
      have h_ineq3 : (g n : ℝ) + C * x^(r*b^2) ≤ (g (n+1 : ℕ) : ℝ) := by
        linarith [h_diff_lower_n]
      calc
        c' * (((n+1 : ℕ) : ℝ)^B) = c' * ((x+1)^B) := by simp [hx_def]
        _ ≤ c' * x^B + C * x^(r*b^2) := h_ineq2
        _ ≤ (g n : ℝ) + C * x^(r*b^2) := by nlinarith
        _ ≤ (g (n+1 : ℕ) : ℝ) := h_ineq3
    intro n hn_pos
    have hn_ge_one : 1 ≤ n := by omega
    exact Nat.le_induction h_base h_ind n hn_ge_one
  refine ⟨c', hc'_pos, hc'_le_one, ?_⟩
  intro n hn
  exact h_main n hn

@[blueprint
  (statement :=                                                                                                                                     )]
lemma exists_c_seq_pos
  (r : ℝ)
  (g : ℕ → ℕ)
  (hr : r > 1/4)
  (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
  (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) :
  ∃ (c : ℕ → ℝ), (∀ k : ℕ, 0 < c k ∧ c k ≤ 1) ∧ (∀ (k : ℕ) (n : ℕ), 0 < n → c k * ((n : ℝ) ^ (b_seq r k)) ≤ (g n : ℝ)) := by
  have h_r_pos : r > 0 := by linarith
  have hg_ge_n (n : ℕ) (hn : 0 < n) : (n : ℝ) ≤ (g n : ℝ) := g_ge_n r g h_r_pos hpos hineq n hn
  have hP0 : ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧ ∀ n : ℕ, 0 < n → c0 * ((n : ℝ) ^ (b_seq r 0)) ≤ (g n : ℝ) := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    intro n hn
    have hb0 : b_seq r 0 = (1 : ℝ) := rfl
    calc
      (1 : ℝ) * ((n : ℝ) ^ (b_seq r 0)) = (1 : ℝ) * ((n : ℝ) ^ (1 : ℝ)) := by rw [hb0]
      _ = (n : ℝ) := by simp
      _ ≤ (g n : ℝ) := hg_ge_n n hn
  have hPstep (k : ℕ) (h : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, 0 < n → c * ((n : ℝ) ^ (b_seq r k)) ≤ (g n : ℝ)) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ ∀ n : ℕ, 0 < n → c' * ((n : ℝ) ^ (b_seq r (k+1))) ≤ (g n : ℝ) := by
    rcases h with ⟨c, hc_pos, hc_le_one, h_bound⟩
    exact exists_c_seq_succ r g hr hpos hineq k c hc_pos hc_le_one h_bound
  have hP : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, 0 < n → c * ((n : ℝ) ^ (b_seq r k)) ≤ (g n : ℝ) := by
    intro k
    induction' k with k ih
    · exact hP0
    · exact hPstep k ih
  choose c hc using hP
  refine ⟨c, ?_, ?_⟩
  · intro k
    exact ⟨(hc k).1, (hc k).2.1⟩
  · intro k n hn
    exact (hc k).2.2 n hn

@[blueprint
  (statement :=                                                          )]
lemma exists_k_with_rb_gt_one (r : ℝ) (hr : r > 1/4) : ∃ k : ℕ, 1 < r * b_seq r k := by
  have hpos : 0 < r := by linarith
  have hM : (1 : ℝ) < r * (4 : ℝ) := by
    linarith
  have h := b_seq_unbounded r hr 4
  rcases h with ⟨k, hk⟩
  use k
  calc
    1 < r * (4 : ℝ) := hM
    _ < r * b_seq r k := mul_lt_mul_of_pos_left hk hpos

@[blueprint
  (statement :=                                                                                                                 )]
lemma exponential_growth (r : ℝ) (g : ℕ → ℕ) (hr : r > 1/4) (hpos : ∀ n : ℕ, 0 < n → 0 < g n) (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ (N : ℕ), ∀ n : ℕ, N ≤ n → (g (n+1) : ℝ) ≥ (1+δ) * (g n : ℝ) := by
  rcases exists_k_with_rb_gt_one r hr with ⟨k, hk⟩
  rcases exists_c_seq_pos r g hr hpos hineq with ⟨c, hc_prop, hc_bound⟩
  have hc_pos : 0 < c k := (hc_prop k).1
  have hc_le_one : c k ≤ 1 := (hc_prop k).2
  have hr_pos : 0 < r := by linarith
  have h_rb_gt_one : 1 < r * b_seq r k := hk
  have h_br_gt_one : 1 < (b_seq r k) * r := by
    calc
      1 < r * b_seq r k := hk
      _ = (b_seq r k) * r := mul_comm _ _
  have h_br_ge_one : (1 : ℝ) ≤ (b_seq r k) * r := by linarith
  set δ := (c k)^r with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    exact Real.rpow_pos_of_pos hc_pos r
  refine ⟨δ, hδ_pos, 1, λ n hn => ?_⟩
  have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hgpos : 0 < g n := hpos n hnpos
  have hg_ge_one_nat : 1 ≤ g n := Nat.succ_le_of_lt hgpos
  have hg_ge_one_real : (1 : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hg_ge_one_nat
  have hg_nonneg : 0 ≤ (g n : ℝ) := Nat.cast_nonneg _
  have hineq' := hineq n hnpos
  have h_bound_g : c k * (((g n : ℕ) : ℝ) ^ (b_seq r k)) ≤ (g (g n) : ℝ) :=
    hc_bound k (g n) (hpos n hnpos)
  let base := ((g n : ℕ) : ℝ) ^ (b_seq r k)
  let prod := (c k) * base
  have h_nonneg_base : 0 ≤ base := by
    dsimp [base]
    positivity
  have h_nonneg_c_k : 0 ≤ (c k) := by linarith
  have h_nonneg_prod : 0 ≤ prod := by
    dsimp [prod]
    positivity
  have h_rpow_bound : prod ^ r ≤ ((g (g n) : ℝ) ^ r) :=
    Real.rpow_le_rpow h_nonneg_prod (by dsimp [prod, base]; exact h_bound_g) (by linarith)
  have h_mul_rpow : prod ^ r = (c k)^r * (base ^ r) := by
    dsimp [prod]
    rw [Real.mul_rpow h_nonneg_c_k h_nonneg_base]
  have h_pow_mul : base ^ r = ((g n : ℝ) ^ ((b_seq r k) * r)) := by
    dsimp [base]
    rw [Real.rpow_mul (Nat.cast_nonneg (g n)) (b_seq r k) r]
  have h_total : (c k)^r * ((g n : ℝ) ^ ((b_seq r k) * r)) ≤ ((g (g n) : ℝ) ^ r) := by
    calc
      (c k)^r * ((g n : ℝ) ^ ((b_seq r k) * r)) = (c k)^r * (base ^ r) := by rw [h_pow_mul]
      _ = prod ^ r := by rw [h_mul_rpow]
      _ ≤ ((g (g n) : ℝ) ^ r) := h_rpow_bound
  have h_diff : (g (n+1) : ℝ) - (g n : ℝ) ≥ ((g (g n) : ℝ) ^ r) := by linarith
  have h_comb : (g (n+1) : ℝ) - (g n : ℝ) ≥ (c k)^r * ((g n : ℝ) ^ ((b_seq r k) * r)) := by
    linarith
  have h_pow_ge : (g n : ℝ) ^ (1 : ℝ) ≤ (g n : ℝ) ^ ((b_seq r k) * r) :=
    Real.rpow_le_rpow_of_exponent_le hg_ge_one_real h_br_ge_one
  have h_pow_one : (g n : ℝ) ^ (1 : ℝ) = (g n : ℝ) := by simp
  have h_gpow_ge : (g n : ℝ) ≤ (g n : ℝ) ^ ((b_seq r k) * r) := by
    calc
      (g n : ℝ) = (g n : ℝ) ^ (1 : ℝ) := by rw [h_pow_one]
      _ ≤ (g n : ℝ) ^ ((b_seq r k) * r) := h_pow_ge
  have h_ineq_factor : (c k)^r * (g n : ℝ) ≤ (c k)^r * ((g n : ℝ) ^ ((b_seq r k) * r)) :=
    mul_le_mul_of_nonneg_left h_gpow_ge (by positivity)
  have h_final : (c k)^r * (g n : ℝ) ≤ (g (n+1) : ℝ) - (g n : ℝ) :=
    le_trans h_ineq_factor h_comb
  have h_temp : (c k)^r * (g n : ℝ) + (g n : ℝ) ≤ (g (n+1) : ℝ) := by
    have h := add_le_add_left h_final (g n : ℝ)
    have hRHS : ((g (n+1) : ℝ) - (g n : ℝ) + (g n : ℝ)) = (g (n+1) : ℝ) := by ring
    exact h.trans (le_of_eq hRHS)
  have h_main : (g (n+1) : ℝ) ≥ (1 + (c k)^r) * (g n : ℝ) := by
    have h_eq : (1 + (c k)^r) * (g n : ℝ) = (c k)^r * (g n : ℝ) + (g n : ℝ) := by ring
    rw [h_eq]
    exact h_temp
  rw [hδ_def]
  exact h_main

@[blueprint (statement :=                                                                                             )]
lemma exp_lower (C : ℝ) (hC : C > 1) (g : ℕ → ℕ) (N : ℕ) (h_exp : ∀ n, N ≤ n → (g (n+1) : ℝ) ≥ C * (g n : ℝ)) : ∀ m, N ≤ m → (g m : ℝ) ≥ C ^ (m - N : ℕ) * (g N : ℝ) := by
  intro m hm
  induction' m with m ih
  · have hN0 : N = 0 := Nat.eq_zero_of_le_zero hm
    subst hN0; simp
  · by_cases hNm : N ≤ m
    · have h_exp_m := h_exp m hNm
      have ih_m := ih hNm
      have h_sub : (m+1 - N : ℕ) = ((m - N : ℕ) + 1) := by omega
      have h_mul : C * (g m : ℝ) ≥ C * (C ^ (m - N : ℕ) * (g N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left ih_m
        linarith
      calc
        (g (m+1) : ℝ) ≥ C * (g m : ℝ) := h_exp_m
        _ ≥ C * (C ^ (m - N : ℕ) * (g N : ℝ)) := h_mul
        _ = (C ^ (m - N : ℕ) * C) * (g N : ℝ) := by ring
        _ = C ^ ((m - N : ℕ) + 1) * (g N : ℝ) := by ring
        _ = C ^ (m+1 - N : ℕ) * (g N : ℝ) := by rw [h_sub]
    · have hN_eq_msucc : N = m+1 := by omega
      subst hN_eq_msucc; simp

@[blueprint (statement :=                                                              )]
lemma exp_gt_pow_mul (C : ℝ) (hC : C > 1) (α : ℝ) (hα : 0 < α) (K : ℝ) : ∃ M : ℝ, ∀ x : ℝ, M ≤ x → K * x ^ α < C ^ x := by
  have hlogC : 0 < Real.log C := Real.log_pos hC
  have h_tendsto := tendsto_exp_mul_div_rpow_atTop α (Real.log C) hlogC
  have h_tendsto' : Filter.Tendsto (fun x : ℝ => C ^ x / x ^ α) Filter.atTop Filter.atTop := by
    have heq : (fun x : ℝ => C ^ x / x ^ α) = (fun x : ℝ => exp (Real.log C * x) / x ^ α) := by
      ext x
      exact by simp [Real.rpow_def_of_pos (by linarith : 0 < C) x]
    rw [heq]
    exact h_tendsto
  rw [tendsto_atTop] at h_tendsto'
  have h_event : ∀ᶠ x : ℝ in atTop, K + 1 ≤ C ^ x / x ^ α :=
    h_tendsto' (K + 1)
  rcases (eventually_atTop.mp h_event) with ⟨M, hM⟩
  let M' := max M 1
  refine ⟨M', ?_⟩
  intro x hx
  have hMx : M ≤ x := le_of_max_le_left hx
  have hx_pos : 0 < x := by
    have hM'_ge_one : 1 ≤ M' := by
      simp [M']
    linarith
  have h : K + 1 ≤ C ^ x / x ^ α := hM x hMx
  have hx_pow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  calc
    K * x ^ α < (K + 1) * x ^ α := by nlinarith
    _ ≤ (C ^ x / x ^ α) * x ^ α := by nlinarith
    _ = C ^ x := by field_simp [hx_pow_pos.ne']

@[blueprint (statement :=                                    )]
lemma rpow_gt_one (C : ℝ) (hC : C > 1) (r : ℝ) (hr : r > 0) : C ^ r > 1 := by
  have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hC hr

  have h1 : (1 : ℝ) ^ r = (1 : ℝ) := Real.one_rpow r
  rw [h1] at h
  exact h

@[blueprint
  (statement :=                                                                                   )]
lemma final_contradiction (r : ℝ) (g : ℕ → ℕ) (hr : r > 1/4) (hpos : ∀ n : ℕ, 0 < n → 0 < g n) (hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) : False := by
  have hrpos : r > 0 := by linarith
  rcases g_succ_sq_le r g hrpos hpos hineq with ⟨N_sq, h_sq⟩
  set N0 := N_sq + 1 with hN0
  have h_upper : ∀ n, N0 ≤ n → ((g (n+1) : ℝ) ^ r) ≤ (g n : ℝ) := by
    intro n hn
    have hn' : N_sq ≤ n - 1 := by omega
    have h := h_sq (n - 1) hn'
    have h1 : (n - 1 : ℕ) + 2 = n + 1 := by omega
    have h2 : (n - 1 : ℕ) + 1 = n := by omega
    simpa [h1, h2] using h
  have hineq' : ∀ n, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) := by
    intro n hnpos
    have h := hineq n hnpos
    have : 0 ≤ (g n : ℝ) := Nat.cast_nonneg _
    linarith
  have h_main : ∀ n, N0 ≤ n → ((g (g n) : ℝ) ^ (r * r)) ≤ (g n : ℝ) := by
    intro n hn
    have hnpos : 0 < n := by
      have : 0 < N0 := by omega
      omega
    have h1 : ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) := hineq' n hnpos
    have h2 : ((g (n+1) : ℝ) ^ r) ≤ (g n : ℝ) := h_upper n hn
    have ha_nonneg : 0 ≤ ((g (g n) : ℝ) ^ r) := by positivity
    have h1_r : ((g (g n) : ℝ) ^ r) ^ r ≤ ((g (n+1) : ℝ) ^ r) :=
      Real.rpow_le_rpow ha_nonneg h1 hrpos.le
    calc
      ((g (g n) : ℝ) ^ (r * r)) = (((g (g n) : ℝ) ^ r) ^ r) := by
        rw [Real.rpow_mul (Nat.cast_nonneg (g (g n))) r r]
      _ ≤ ((g (n+1) : ℝ) ^ r) := h1_r
      _ ≤ (g n : ℝ) := h2
  rcases exists_c_seq_pos r g hr hpos hineq with ⟨c, hc_pos_le, hc_bound⟩
  have hc_pos : ∀ k, 0 < c k := λ k => (hc_pos_le k).1
  have hc_le_one : ∀ k, c k ≤ 1 := λ k => (hc_pos_le k).2
  have hr_sq_pos : 0 < r ^ 2 := by positivity
  set M := 1 / (r ^ 2) with hM_def
  rcases b_seq_unbounded r hr M with ⟨k, hk⟩
  set B := b_seq r k with hB_def
  set C0 := c k with hC0_def
  have hC0_pos : 0 < C0 := hc_pos k
  have h_B_pos : 0 < B := by
    have hMpos : 0 < M := by
      dsimp [M]
      positivity
    linarith
  have h_rB_gt_one : 1 < B * (r ^ 2) := by
    calc
      1 = M * (r ^2) := by
        dsimp [M]
        field_simp [hr_sq_pos.ne']
      _ < B * (r ^2) := mul_lt_mul_of_pos_right hk hr_sq_pos
  set d := B * (r ^2) - 1 with hd_def
  have hd_pos : 0 < d := by
    dsimp [d]
    linarith

  have h_ineq_simplified : ∀ n, N0 ≤ n → C0 ^ (r ^2) * ((g n : ℝ) ^ (B * r ^2)) ≤ (g n : ℝ) := by
    intro n hn
    have hnpos : 0 < n := by
      have : 0 < N0 := by omega
      omega
    have ha_pos : 0 < (g n : ℝ) := by exact_mod_cast hpos n hnpos
    have h_bound_gn : C0 * ((g n : ℝ) ^ B) ≤ (g (g n) : ℝ) := by
      simpa [hC0_def, hB_def] using hc_bound k (g n) (hpos n hnpos)
    have h_pos_C0 : 0 ≤ C0 := le_of_lt hC0_pos
    have h_pos_gnB : 0 ≤ ((g n : ℝ) ^ B) := by positivity
    have h_left : ((C0 : ℝ) * ((g n : ℝ) ^ B)) ^ (r ^2) = C0 ^ (r ^2) * ((g n : ℝ) ^ (B * r ^2)) := by
      calc
        ((C0 : ℝ) * ((g n : ℝ) ^ B)) ^ (r ^2) = (C0 ^ (r ^2)) * (((g n : ℝ) ^ B) ^ (r ^2)) := by
          rw [Real.mul_rpow h_pos_C0 h_pos_gnB (z := r ^2)]
        _ = C0 ^ (r ^2) * ((g n : ℝ) ^ (B * (r ^2))) := by
          rw [Real.rpow_mul (Nat.cast_nonneg (g n)) B (r ^2)]
        _ = C0 ^ (r ^2) * ((g n : ℝ) ^ (B * r ^2)) := by ring
    have h_pow : ((C0 : ℝ) * ((g n : ℝ) ^ B)) ^ (r ^2) ≤ ((g (g n) : ℝ) ^ (r ^2)) := by
      refine Real.rpow_le_rpow (by positivity) h_bound_gn (by positivity : 0 ≤ r ^2)
    have h_main_n : ((g (g n) : ℝ) ^ (r * r)) ≤ (g n : ℝ) := h_main n hn
    calc
      C0 ^ (r ^2) * ((g n : ℝ) ^ (B * r ^2)) = ((C0 : ℝ) * ((g n : ℝ) ^ B)) ^ (r ^2) := by
        rw [← h_left]
      _ ≤ ((g (g n) : ℝ) ^ (r ^2)) := h_pow
      _ = ((g (g n) : ℝ) ^ (r * r)) := by ring
      _ ≤ (g n : ℝ) := h_main_n
  have h_ineq_simplified' : ∀ n, N0 ≤ n → C0 ^ (r ^2) * ((g n : ℝ) ^ (d+1)) ≤ (g n : ℝ) := by
    intro n hn
    have h_exp_eq : B * r ^2 = d + 1 := by
      dsimp [d]
      ring
    rw [← h_exp_eq]
    exact h_ineq_simplified n hn
  have h_cancel : ∀ n, N0 ≤ n → C0 ^ (r ^2) * ((g n : ℝ) ^ d) ≤ 1 := by
    intro n hn
    have hnpos : 0 < n := by
      have : 0 < N0 := by omega
      omega
    have ha_pos : 0 < (g n : ℝ) := by exact_mod_cast hpos n hnpos
    have h_rpow_add : (g n : ℝ) ^ (d + 1) = ((g n : ℝ) ^ d) * (g n : ℝ) := by
      rw [Real.rpow_add ha_pos d 1, Real.rpow_one (g n : ℝ)]
    have h_ineq_simpl_rewritten : C0 ^ (r ^2) * (((g n : ℝ) ^ d) * (g n : ℝ)) ≤ (g n : ℝ) := by
      calc
        C0 ^ (r ^2) * (((g n : ℝ) ^ d) * (g n : ℝ)) = C0 ^ (r ^2) * ((g n : ℝ) ^ (d+1)) := by rw [h_rpow_add]
        _ ≤ (g n : ℝ) := h_ineq_simplified' n hn
    have h_mul : (C0 ^ (r ^2) * ((g n : ℝ) ^ d)) * (g n : ℝ) ≤ 1 * (g n : ℝ) := by
      calc
        (C0 ^ (r ^2) * ((g n : ℝ) ^ d)) * (g n : ℝ) = C0 ^ (r ^2) * (((g n : ℝ) ^ d) * (g n : ℝ)) := by ring
        _ ≤ (g n : ℝ) := h_ineq_simpl_rewritten
        _ = 1 * (g n : ℝ) := by ring
    exact le_of_mul_le_mul_right h_mul ha_pos
  have hC0r2_pos : 0 < C0 ^ (r ^2) := by positivity
  have h_exists_n : ∃ n : ℕ, 1 / (C0 ^ (r ^2)) < (n : ℝ) ^ d := by
    set K := 1 / (C0 ^ (r ^2)) with hK_def
    have hKpos' : 0 < K := by
      dsimp [K]
      positivity
    set M := K ^ (1/d) with hM_def
    have hMpos : 0 ≤ M := by positivity
    rcases exists_nat_gt M with ⟨n, hn⟩
    have hn_real : (n : ℝ) > M := by exact_mod_cast hn
    have h_pow_lt : M ^ d < (n : ℝ) ^ d :=
      Real.rpow_lt_rpow hMpos hn_real hd_pos
    have hMpow_eq_K : M ^ d = K := by
      dsimp [M]
      calc
        (K ^ (1/d)) ^ d = K ^ ((1/d) * d) := by rw [Real.rpow_mul (by positivity : 0 ≤ K) (1/d) d]
        _ = K ^ (1 : ℝ) := by field_simp [hd_pos.ne']
        _ = K := by rw [Real.rpow_one]
    rw [hMpow_eq_K] at h_pow_lt
    exact ⟨n, h_pow_lt⟩
  rcases h_exists_n with ⟨n, hn⟩
  set n' := max n N0 with hn'_def
  have hn'_ge_n : n ≤ n' := le_max_left _ _
  have hn'_ge_N0 : N0 ≤ n' := le_max_right _ _
  have hn'_pos : 0 < n' := by
    have hnpos : 0 < n := by
      by_contra! hle
      have hn0 : n = 0 := by omega
      subst hn0
      have hzero_pow : (0 : ℝ) ^ d = 0 := by simp [hd_pos.ne']
      simp [hzero_pow] at hn
      have hpos : 0 < 1 / (C0 ^ (r ^2)) := by positivity
      linarith
    omega
  have h_pow_ineq' : (n : ℝ) ^ d ≤ (n' : ℝ) ^ d :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn'_ge_n) hd_pos.le
  have h_gn'_ge_n' : (n' : ℝ) ≤ (g n' : ℝ) := g_ge_n r g hrpos hpos hineq n' hn'_pos
  have h_pow_ineq'' : (n' : ℝ) ^ d ≤ (g n' : ℝ) ^ d :=
    Real.rpow_le_rpow (Nat.cast_nonneg n') h_gn'_ge_n' hd_pos.le
  have h_contra : 1 < C0 ^ (r ^2) * ((g n' : ℝ) ^ d) := by
    calc
      1 = C0 ^ (r ^2) * (1 / (C0 ^ (r ^2))) := by field_simp [hC0r2_pos.ne']
      _ = C0 ^ (r ^2) * (1 / (C0 ^ (r ^2))) := rfl
      _ < C0 ^ (r ^2) * ((n : ℝ) ^ d) := by
        refine mul_lt_mul_of_pos_left hn hC0r2_pos
      _ ≤ C0 ^ (r ^2) * ((n' : ℝ) ^ d) := mul_le_mul_of_nonneg_left h_pow_ineq' (by positivity)
      _ ≤ C0 ^ (r ^2) * ((g n' : ℝ) ^ d) := mul_le_mul_of_nonneg_left h_pow_ineq'' (by positivity)
  have h_ineq := h_cancel n' hn'_ge_N0
  linarith

@[blueprint
  (statement :=                                                                                                           )]
lemma no_solution (r : ℝ) (hr : r > 1/4) : ¬ ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧ (∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n+1) : ℝ) - (g n : ℝ)) := by
  intro h
  rcases h with ⟨g, hpos, hineq⟩
  exact final_contradiction r g hr hpos hineq

@[blueprint
  (statement :=                                              )]
lemma upper_bound (r : ℝ) (hr_set : r ∈ {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧ ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}) : r ≤ putnam_2025_b6_solution := by
  rcases hr_set with ⟨g, hpos, hineq⟩
  by_cases h : r > 1/4
  · exact absurd ⟨g, hpos, hineq⟩ (no_solution r h)
  · have hsol : putnam_2025_b6_solution = (1/4 : ℝ) := rfl
    rw [hsol]
    linarith

@[blueprint
  (statement :=                                                                                   )]
lemma mem_set : putnam_2025_b6_solution ∈ {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧ ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)} := by
  let g : ℕ → ℕ := λ n => n * n
  have hpos : ∀ n : ℕ, 0 < n → 0 < g n := by
    intro n hn; exact mul_pos hn hn
  have hineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ (1/4 : ℝ)) ≤ ((g (n+1) : ℝ) - (g n : ℝ)) := by
    intro n hn
    have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn.le
    have hsub : (g (n+1) : ℝ) - (g n : ℝ) = 2*(n : ℝ)+1 := by
      simp [g, sq]
      ring
    have hgg_pow : ((g (g n) : ℝ) ^ (1/4 : ℝ)) = (n : ℝ) := by
      have htemp : (g (g n) : ℝ) = ((n : ℝ)^(4 : ℝ)) := by
        calc
          (g (g n) : ℝ) = ((n : ℝ)^2)^2 := by simp [g, sq]
          _ = (n : ℝ)^(2*2 : ℕ) := by rw [← pow_mul (n : ℝ) 2 2]
          _ = (n : ℝ)^(4 : ℕ) := by norm_num
          _ = (n : ℝ)^(4 : ℝ) := by simpa using (Real.rpow_natCast (n : ℝ) 4).symm
      rw [htemp]
      calc
        ((n : ℝ)^(4 : ℝ)) ^ (1/4 : ℝ) = (n : ℝ)^((4 : ℝ)*(1/4 : ℝ)) := by rw [Real.rpow_mul hn']
        _ = (n : ℝ)^(1 : ℝ) := by ring
        _ = (n : ℝ) := by simp
    have hineq' : (n : ℝ) ≤ 2*(n : ℝ)+1 := by nlinarith
    linarith
  refine ⟨g, hpos, hineq⟩

@[blueprint (statement :=                                                                                                                                             )]
theorem putnam_2025_b6 :
    IsGreatest
      {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
        ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}
      putnam_2025_b6_solution := by
  refine ⟨mem_set, ?_⟩
  intro r hr_set
  exact upper_bound r hr_set
