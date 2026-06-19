import Mathlib

open Real
open Set

noncomputable abbrev putnam_2025_a2_solution : ℝ × ℝ := (1 / π, 4 / π ^ 2)

lemma cos_ge_one_sub_two_div_pi_mul {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (π/2)) :
    cos x ≥ 1 - (2/π) * x := by
  have h_concave : ConcaveOn ℝ (Icc (-(π/2)) (π/2)) cos :=
    strictConcaveOn_cos_Icc.concaveOn
  have h0_mem : (0 : ℝ) ∈ Icc (-(π/2)) (π/2) := by
    have hp2 : -(π/2) ≤ (0 : ℝ) := by nlinarith [pi_pos]
    have h0p : (0 : ℝ) ≤ π/2 := by nlinarith [pi_pos]
    exact ⟨hp2, h0p⟩
  have hp_mem : (π/2 : ℝ) ∈ Icc (-(π/2)) (π/2) := by
    have h_low : -(π/2) ≤ π/2 := by nlinarith [pi_pos]
    exact ⟨h_low, le_refl _⟩
  have hx_mem : x ∈ Icc (-(π/2)) (π/2) := by
    rcases hx with ⟨hx0, hx1⟩
    have h_low : -(π/2) ≤ x := by nlinarith [pi_pos]
    exact ⟨h_low, hx1⟩
  set t := (2/π) * x with ht
  have ht_nonneg' : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg (by positivity) hx.1
  have ht_le_one : t ≤ 1 := by
    rw [ht]
    calc
      (2/π) * x ≤ (2/π) * (π/2) := mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ = 1 := by field_simp [pi_pos.ne']
  have ht_nonneg : 0 ≤ 1 - t := by nlinarith
  have h_sum : (1 - t) + t = 1 := by ring
  have h_comb : (1 - t) • (0 : ℝ) + t • (π/2 : ℝ) = x := by
    simp [ht]
    field_simp [pi_pos.ne']
  have h_ineq : (1 - t) • cos (0 : ℝ) + t • cos (π/2 : ℝ) ≤ cos x := by
    have h := h_concave.2 h0_mem hp_mem ht_nonneg ht_nonneg' h_sum
    rw [h_comb] at h
    exact h
  have h_left : (1 - t) • cos (0 : ℝ) + t • cos (π/2 : ℝ) = 1 - t := by
    simp [cos_zero, cos_pi_div_two]
  rw [h_left] at h_ineq
  rw [ht]
  linarith

lemma sin_ge_x_sub_x_sq_div_pi {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (π/2)) : sin x ≥ x - x^2/π := by
  set P := fun t : ℝ => sin t - t + t^2/π with hP
  have hP0 : P 0 = 0 := by
    simp [hP]
  have hP_deriv (t : ℝ) : HasDerivAt P (cos t - 1 + 2*t/π) t := by
    rw [hP]
    have h1 : HasDerivAt sin (cos t) t := hasDerivAt_sin t
    have h2 : HasDerivAt (fun u => u) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun u => u^2/π) (2*t/π) t := by
      have : HasDerivAt (fun u : ℝ => u^2) (2*t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa [div_eq_mul_inv] using this.mul_const (1/π)
    exact ((h1.sub h2).add h3)
  have h_deriv_nonneg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (π/2)) : 0 ≤ deriv P t := by
    rw [(hP_deriv t).deriv]
    have hcos : cos t ≥ 1 - (2/π)*t :=
      cos_ge_one_sub_two_div_pi_mul ⟨ht.1.le, ht.2.le⟩
    have hcos' : cos t ≥ 1 - 2*t/π := by
      have : (2/π)*t = 2*t/π := by ring
      rw [this] at hcos
      exact hcos
    linarith
  by_cases hx0 : x = 0
  · subst x; simp [hP]
  · have hxpos : 0 < x := by
      by_contra! H
      have hxeq0 : x = 0 := le_antisymm H hx.1
      exact hx0 hxeq0
    have h_cont : ContinuousOn P (Icc (0 : ℝ) x) := by
      rw [hP]
      refine ((continuous_sin.sub continuous_id).add ?_).continuousOn
      refine (continuous_id.pow 2).div_const π
    have h_diff : DifferentiableOn ℝ P (Ioo (0 : ℝ) x) := by
      intro y hy
      exact (hP_deriv y).differentiableAt.differentiableWithinAt
    have h_slope := exists_deriv_eq_slope P (by linarith) h_cont h_diff
    rcases h_slope with ⟨c, hc, h_eq⟩
    have hc_mem : c ∈ Ioo (0 : ℝ) (π/2) := by
      rcases hc with ⟨hc1, hc2⟩
      exact ⟨hc1, lt_of_lt_of_le hc2 hx.2⟩
    have h_nonneg : 0 ≤ deriv P c := h_deriv_nonneg c hc_mem
    rw [h_eq] at h_nonneg
    rw [hP0, sub_zero] at h_nonneg
    rcases (div_nonneg_iff.mp h_nonneg) with (⟨hPx_nonneg, _⟩ | ⟨_, hx_nonpos⟩)
    · rw [hP] at hPx_nonneg
      nlinarith
    · nlinarith

lemma lower_bound_ineq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) π) : (1/π) * x * (π - x) ≤ sin x := by
  rcases hx with ⟨hx0, hx1⟩
  by_cases hxle : x ≤ π/2
  · have hx_mem : x ∈ Icc (0 : ℝ) (π/2) := ⟨hx0, hxle⟩
    have h := sin_ge_x_sub_x_sq_div_pi hx_mem
    calc
      (1/π) * x * (π - x) = x - x^2/π := by
        ring
        field_simp [pi_pos.ne']
        ring
      _ ≤ sin x := h
  · set y := π - x with hy
    have hy0 : 0 ≤ y := by nlinarith
    have hy1 : y ≤ π/2 := by nlinarith
    have hy_mem : y ∈ Icc (0 : ℝ) (π/2) := ⟨hy0, hy1⟩
    have h := sin_ge_x_sub_x_sq_div_pi hy_mem
    rw [show sin y = sin x by rw [hy, Real.sin_pi_sub]] at h
    have hcalc : (1/π) * x * (π - x) = (1/π) * y * (π - y) := by
      rw [hy]
      ring
    rw [hcalc]
    have hcalc2 : (1/π) * y * (π - y) = y - y^2/π := by
      ring
      field_simp [pi_pos.ne']
      ring
    rw [hcalc2]
    exact h

lemma N_nonpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) : t * sin t - 2*(1 - cos t) ≤ 0 := by
  rcases ht with ⟨ht0, ht1⟩
  set u := t/2 with hu
  have hu0 : 0 ≤ u := by nlinarith
  have h_expr : t * sin t - 2*(1 - cos t) = 4 * sin u * (u * cos u - sin u) := by
    rw [hu]
    have hsin_t : sin t = 2 * sin u * cos u := by
      rw [show t = 2*u by ring, Real.sin_two_mul]
    have hcos_one_sub : 1 - cos t = 2 * sin u ^ 2 := by
      rw [show t = 2*u by ring]
      rw [Real.cos_two_mul u]
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [hsin_t, hcos_one_sub]
    ring
  rw [h_expr]
  have hsin_nonneg : 0 ≤ sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by nlinarith)
  by_cases hu_eq_pi_div_two : u = π/2
  · rw [hu_eq_pi_div_two]
    have hval : (π/2 : ℝ) * cos (π/2) - sin (π/2) = -1 := by
      simp [cos_pi_div_two, sin_pi_div_two]
    rw [hval]
    rw [sin_pi_div_two]
    nlinarith
  · have hu_lt : u < π/2 := by
      have : u ≤ π/2 := by nlinarith
      exact lt_of_le_of_ne this hu_eq_pi_div_two
    have hcos_pos : 0 < cos u := cos_pos_of_mem_Ioo ⟨by nlinarith, hu_lt⟩
    have h_tan : u ≤ tan u := Real.le_tan hu0 hu_lt
    rw [Real.tan_eq_sin_div_cos u] at h_tan
    have h_mul : u * cos u ≤ sin u := by
      calc
        u * cos u ≤ (sin u / cos u) * cos u := mul_le_mul_of_nonneg_right h_tan hcos_pos.le
        _ = sin u := by field_simp [hcos_pos.ne']
    nlinarith

lemma deriv_one_sub_cos_div_sq (s : ℝ) (hs : s ≠ 0) : HasDerivAt (fun u => (1 - cos u)/u^2) ((s * sin s - 2*(1 - cos s))/s^3) s := by
  have h_num : HasDerivAt (fun u : ℝ => 1 - cos u) (sin s) s := by
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s (1 : ℝ)
    have h2 : HasDerivAt cos (-sin s) s := hasDerivAt_cos s
    have h := h1.sub h2
    have h_func : ((fun u : ℝ => (1 : ℝ)) - cos) = (fun u => 1 - cos u) := by
      ext u; simp
    have h_deriv : 0 - (-sin s) = sin s := by ring
    rw [h_func, h_deriv] at h
    exact h
  have h_denom : HasDerivAt (fun u : ℝ => u^2) (2*s) s := by
    simpa using hasDerivAt_pow 2 s
  have h_gt_ne : (s^2 : ℝ) ≠ 0 := by
    simp [hs]
  have h_div := h_num.div h_denom h_gt_ne
  have h_simp : (sin s * s ^ 2 - (1 - cos s) * (2 * s)) / (s ^ 2) ^ 2 = (s * sin s - 2*(1 - cos s))/s^3 := by
    field_simp [hs]
  simpa [h_simp] using h_div

lemma one_sub_cos_div_sq_ge_four_div_pi_sq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/2)) : cos t ≤ 1 - (4/π^2) * t ^ 2 := by
  rcases ht with ⟨ht0, ht1⟩
  by_cases ht_eq : t = 0
  · subst t; simp
  · by_cases ht_half_eq : t = π/2
    · subst t
      rw [cos_pi_div_two]
      have hcalc : (4/π^2) * ((π/2)^2) = 1 := by
        field_simp [pi_pos.ne']
        ring
      rw [hcalc]
      norm_num
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      have ht_lt_half : t < π/2 := lt_of_le_of_ne ht1 ht_half_eq
      set f := fun s : ℝ => (1 - cos s)/s^2 with hf
      have hf_cont : ContinuousOn f (Icc t (π/2)) := by
        rw [hf]
        refine ((continuousOn_const.sub continuousOn_cos).div (continuous_id.pow 2).continuousOn ?_)
        intro s hs
        rcases hs with ⟨hs1, hs2⟩
        have hs0 : s ≠ 0 := by nlinarith
        simp [hs0]
      have hf_diff : DifferentiableOn ℝ f (Ioo t (π/2)) := by
        intro s hs
        have hs_ne : s ≠ 0 := by
          rcases hs with ⟨hs1, hs2⟩
          nlinarith
        have h_deriv : HasDerivAt f ((s * sin s - 2*(1 - cos s))/s^3) s := by
          rw [hf]
          exact deriv_one_sub_cos_div_sq s hs_ne
        exact h_deriv.differentiableAt.differentiableWithinAt
      have h_mvt := exists_deriv_eq_slope f ht_lt_half hf_cont hf_diff
      rcases h_mvt with ⟨c, hc, h_eq⟩

      rcases hc with ⟨hc_t, hc_half⟩
      have hc_ne : c ≠ 0 := by nlinarith
      have hc_mem : c ∈ Icc (0 : ℝ) π := by
        constructor <;> nlinarith
      have h_deriv_nonpos : deriv f c ≤ 0 := by
        rw [hf]
        have h_has_deriv : HasDerivAt (fun s : ℝ => (1 - cos s)/s^2) ((c * sin c - 2*(1 - cos c))/c^3) c :=
          deriv_one_sub_cos_div_sq c hc_ne
        rw [h_has_deriv.deriv]
        have hN_nonpos : c * sin c - 2*(1 - cos c) ≤ 0 := N_nonpos hc_mem
        have hc_pos : 0 < c := by nlinarith
        have hc_cube_pos : 0 < c^3 := pow_pos hc_pos 3
        exact div_nonpos_of_nonpos_of_nonneg hN_nonpos (by positivity)
      have h_denom_pos : 0 < (π/2) - t := by nlinarith
      rw [h_eq] at h_deriv_nonpos

      have h_diff_nonpos : f (π/2) - f t ≤ 0 := by
        rcases (div_nonpos_iff.mp h_deriv_nonpos) with (⟨hpos, hneg⟩ | ⟨hneg, hpos⟩)
        ·
          nlinarith
        ·
          exact hneg
      have h_f_half : f (π/2) = 4/π^2 := by
        rw [hf]
        simp [cos_pi_div_two]
        ring
      rw [h_f_half] at h_diff_nonpos

      have h_ineq : f t ≥ 4/π^2 := by linarith
      rw [hf] at h_ineq

      have ht_sq_pos : 0 < t^2 := by positivity

      have h_mul := (le_div_iff₀ ht_sq_pos).mp h_ineq

      nlinarith

lemma upper_bound_ineq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) π) : sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  rcases hx with ⟨hx0, hx1⟩
  by_cases hxle : x ≤ π/2
  ·
    set t := π/2 - x with ht
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : t ≤ π/2 := by nlinarith
    have ht_mem : t ∈ Icc (0 : ℝ) (π/2) := ⟨ht0, ht1⟩
    have h_cos_bound := one_sub_cos_div_sq_ge_four_div_pi_sq ht_mem

    have hsin_eq : sin x = cos t := by
      rw [ht]
      rw [Real.cos_pi_div_two_sub]
    have h_quad_eq : (4 / π ^ 2) * x * (π - x) = 1 - (4/π^2) * t ^ 2 := by
      rw [ht]
      field_simp [pi_pos.ne']
      ring
    rw [hsin_eq, h_quad_eq]
    exact h_cos_bound
  ·
    set y := π - x with hy
    have hy0 : 0 ≤ y := by nlinarith
    have hy1 : y ≤ π/2 := by nlinarith
    have hy_mem : y ∈ Icc (0 : ℝ) (π/2) := ⟨hy0, hy1⟩
    have h_cos_bound := one_sub_cos_div_sq_ge_four_div_pi_sq hy_mem

    set s := π/2 - y with hs
    have hs0 : 0 ≤ s := by nlinarith
    have hs1 : s ≤ π/2 := by nlinarith
    have hs_mem : s ∈ Icc (0 : ℝ) (π/2) := ⟨hs0, hs1⟩
    have h_cos_bound2 := one_sub_cos_div_sq_ge_four_div_pi_sq hs_mem
    have hsin_eq : sin y = cos s := by
      rw [hs]
      rw [Real.cos_pi_div_two_sub]
    have h_quad_eq : (4 / π ^ 2) * y * (π - y) = 1 - (4/π^2) * s ^ 2 := by
      rw [hs]
      field_simp [pi_pos.ne']
      ring

    have h_sin_eq2 : sin x = sin y := by rw [hy, Real.sin_pi_sub]
    have h_quad_eq2 : (4 / π ^ 2) * x * (π - x) = (4 / π ^ 2) * y * (π - y) := by
      rw [hy]
      ring
    rw [h_sin_eq2, h_quad_eq2, hsin_eq, h_quad_eq]
    exact h_cos_bound2

lemma optimal_a (a' : ℝ) (ha' : ∀ x ∈ Icc (0 : ℝ) π, a' * x * (π - x) ≤ sin x) : a' ≤ 1/π := by
  by_contra! h

  have ha_pos : a' > 0 := by
    have : 0 < 1/π := by positivity
    linarith
  have h_mul : a' * π > 1 := by

    have htemp := mul_lt_mul_of_pos_right h pi_pos
    field_simp [pi_pos.ne'] at htemp

    simpa [mul_comm] using htemp
  have h_div : 1 / a' < π := by
    have htemp : (1 : ℝ) / a' < (a' * π) / a' := div_lt_div_of_pos_right h_mul ha_pos
    simpa [ha_pos.ne'] using htemp
  set x := (π - 1/a') / 2 with hx
  have hx_pos : 0 < x := by
    rw [hx]
    have : 0 < π - 1/a' := by linarith
    positivity
  have hx_lt_pi : x < π := by
    have : 0 < 1/a' := by positivity
    nlinarith
  have hx_mem : x ∈ Icc (0 : ℝ) π := ⟨hx_pos.le, hx_lt_pi.le⟩
  have ha'_ineq : a' * x * (π - x) > sin x := by
    have h1 : a' * (π - x) > 1 := by
      rw [hx]
      have hcalc : π - (π - 1/a')/2 = (π + 1/a')/2 := by ring
      rw [hcalc]
      field_simp [ha_pos.ne']
      nlinarith
    have hsin : sin x ≤ x := Real.sin_le hx_pos.le
    nlinarith
  have h_contra := ha' x hx_mem
  nlinarith

lemma optimal_b (b' : ℝ) (hb' : ∀ x ∈ Icc (0 : ℝ) π, sin x ≤ b' * x * (π - x)) : 4 / π ^ 2 ≤ b' := by
  have h_half_mem : π/2 ∈ Icc (0 : ℝ) π := by
    have hπ := Real.pi_pos
    constructor <;> nlinarith
  have h := hb' (π/2) h_half_mem
  rw [Real.sin_pi_div_two] at h

  have hcalc : b' * (π/2) * (π - π/2) = b' * (π^2/4) := by ring
  rw [hcalc] at h

  have hpos : 0 < π^2/4 := by positivity
  calc
    4/π^2 = (1 : ℝ) * (4/π^2) := by ring
    _ ≤ (b' * (π^2/4)) * (4/π^2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = b' := by field_simp [pi_pos.ne']

theorem putnam_2025_a2 (a b : ℝ) :
  ((a, b) = putnam_2025_a2_solution) ↔
  (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
   IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  constructor
  · intro h
    rcases Prod.mk.inj h with ⟨ha, hb⟩
    subst ha; subst hb
    have h_greatest : IsGreatest {a' : ℝ | ∀ x ∈ Icc (0 : ℝ) π, a' * x * (π - x) ≤ sin x} (1 / π) :=
      ⟨lower_bound_ineq, fun a' ha' => optimal_a a' ha'⟩
    have h_least : IsLeast {b' : ℝ | ∀ x ∈ Icc (0 : ℝ) π, sin x ≤ b' * x * (π - x)} (4 / π ^ 2) :=
      ⟨upper_bound_ineq, fun b' hb' => optimal_b b' hb'⟩
    exact And.intro h_greatest h_least
  · intro ⟨h_greatest, h_least⟩
    rcases h_greatest with ⟨ha_mem, ha_ub⟩
    rcases h_least with ⟨hb_mem, hb_lb⟩
    have ha_ub' : ∀ x ∈ {a' : ℝ | ∀ x ∈ Icc (0 : ℝ) π, a' * x * (π - x) ≤ sin x}, x ≤ a :=
      mem_upperBounds.mp ha_ub
    have hb_lb' : ∀ x ∈ {b' : ℝ | ∀ x ∈ Icc (0 : ℝ) π, sin x ≤ b' * x * (π - x)}, b ≤ x :=
      mem_lowerBounds.mp hb_lb
    have ha_eq : a = 1 / π := by
      apply le_antisymm
      · exact optimal_a a ha_mem
      · exact ha_ub' (1 / π) lower_bound_ineq
    have hb_eq : b = 4 / π ^ 2 := by
      apply le_antisymm
      · exact hb_lb' (4 / π ^ 2) upper_bound_ineq
      · exact optimal_b b hb_mem
    calc
      (a, b) = (1 / π, b) := by rw [ha_eq]
      _ = (1 / π, 4 / π ^ 2) := by rw [hb_eq]
      _ = putnam_2025_a2_solution := rfl