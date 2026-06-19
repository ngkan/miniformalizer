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
open Set

@[blueprint (statement :=                                                   )]
noncomputable abbrev putnam_2025_a2_solution : ℝ × ℝ := (1 / π, 4 / (π ^ 2))

@[blueprint (statement :=                                   )]
noncomputable def p (x : ℝ) : ℝ := x * (π - x)

@[blueprint (statement :=                                             )]
lemma p_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) π) : 0 ≤ p x := by
  simpa [p] using mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

@[blueprint (statement :=                                             )]
lemma p_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) π) : 0 < p x := by
  rcases hx with ⟨hx_left, hx_right⟩
  rw [p]
  exact mul_pos hx_left (sub_pos.mpr hx_right)

@[blueprint (statement :=                                                           )]
lemma sin_concave_on_Icc : ConcaveOn ℝ (Set.Icc (0 : ℝ) π) sin := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc (0 : ℝ) π) ?_ ?_ ?_ ?_
  · exact Real.continuous_sin.continuousOn
  · exact Real.differentiable_sin.differentiableOn
  · rw [Real.deriv_sin]
    exact Real.differentiable_cos.differentiableOn
  · intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) π := by
      rw [interior_Icc] at hx
      exact hx
    have hx0 : 0 ≤ x := hx'.1.le
    have hxp : x ≤ π := hx'.2.le
    have hsin_nonneg : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0 hxp
    have hsecond : deriv^[(2 : ℕ)] sin x = -sin x := by
      calc
        deriv^[(2 : ℕ)] sin x = deriv (deriv sin) x := rfl
        _ = deriv cos x := by rw [Real.deriv_sin]
        _ = -sin x := by rw [Real.deriv_cos]
    rw [hsecond]
    linarith

@[blueprint (statement :=                                                                                                                                 )]
lemma sin_ge_chord {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hx' : a < b) (hx : x ∈ Set.Icc a b) : sin x ≥ ((sin b - sin a) / (b - a)) * (x - a) + sin a := by
  rcases hx with ⟨hax, hxb⟩
  have ha_mem : a ∈ Set.Icc (0 : ℝ) π := ⟨ha, le_trans (by linarith) hb⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) π := ⟨by linarith, hb⟩
  set t := (x - a) / (b - a) with ht_def
  have ht_nonneg : 0 ≤ t := by
    have hnum : 0 ≤ x - a := sub_nonneg.mpr hax
    have hden : 0 ≤ b - a := sub_nonneg.mpr (by linarith)
    exact div_nonneg hnum hden
  have ht_le_one : t ≤ 1 := by
    have hnum_le : x - a ≤ b - a := sub_le_sub_right hxb a
    exact (div_le_one (by linarith)).mpr hnum_le
  have hsum : (1 - t) + t = 1 := by ring
  have h_nonneg1 : 0 ≤ 1 - t := by linarith
  have h_nonneg_t : 0 ≤ t := ht_nonneg
  have h_eq : x = (1 - t) * a + t * b := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hx')]
    ring
  calc
    sin x = sin ((1 - t) * a + t * b) := by rw [h_eq]
    _ ≥ (1 - t) * sin a + t * sin b := by
      have h := sin_concave_on_Icc.2 ha_mem hb_mem h_nonneg1 h_nonneg_t hsum
      simpa [smul_eq_mul] using h
    _ = ((sin b - sin a) / (b - a)) * (x - a) + sin a := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr hx')]
      ring

@[blueprint (statement :=                                           )]
lemma sin_ge_chord_0_pi_div_four (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (π/4)) : sin x ≥ (2 * Real.sqrt 2 / π) * x := by
  have ha : (0 : ℝ) ≤ 0 := le_refl _
  have hb : π/4 ≤ π := by nlinarith [Real.pi_pos]
  have hx' : (0 : ℝ) < π/4 := by nlinarith [Real.pi_pos]
  have h_lower := sin_ge_chord ha hb hx' hx
  have hRHS : ((sin (π/4) - sin 0) / (π/4 - 0)) * (x - 0) + sin 0 = ((2 * Real.sqrt 2) / π) * x := by
    simp [sin_zero, sin_pi_div_four]
    left
    field_simp [Real.pi_pos.ne']
    ring
  linarith

@[blueprint (statement :=                                     )]
lemma sin_ge_sub_cube (x : ℝ) (hx : 0 ≤ x) : x - (x ^ 3) / 6 ≤ sin x := by
  set f := fun x : ℝ => sin x - (x - x ^ 3 / 6) with hf
  have hf0 : f 0 = 0 := by
    simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    ·
      refine (Continuous.sub ?_ ?_).continuousOn
      · exact continuous_sin
      · refine Continuous.sub continuous_id ?_
        continuity
    ·
      intro x hx
      have hx_pos : 0 < x := by
        rw [interior_Ici] at hx
        exact Set.mem_Ioi.mp hx
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.sub ?_ ?_
      · exact Real.differentiableAt_sin
      · refine DifferentiableAt.sub ?_ ?_
        · exact differentiableAt_id
        · exact ((differentiableAt_id.pow 3).div_const 6)
    ·
      intro x hx
      have hx_pos : 0 < x := by
        rw [interior_Ici] at hx
        exact Set.mem_Ioi.mp hx
      have hderiv : deriv f x = cos x - 1 + x ^ 2 / 2 := by
        have h_hasDeriv : HasDerivAt f (cos x - 1 + x ^ 2 / 2) x := by
          have h1 : HasDerivAt sin (cos x) x := by
            simpa using hasDerivAt_sin x
          have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - (3 * x ^ 2) / 6) x := by
            have h_id : HasDerivAt id (1 : ℝ) x := hasDerivAt_id x
            have h_cube : HasDerivAt (fun x : ℝ => x ^ 3 / 6) ((3 * x ^ 2) / 6) x := by
              have := (hasDerivAt_pow 3 x).div_const 6
              simpa [div_eq_mul_inv] using this
            exact HasDerivAt.sub h_id h_cube
          have h_sub : HasDerivAt (fun x : ℝ => sin x - (x - x ^ 3 / 6)) (cos x - (1 - (3 * x ^2) / 6)) x :=
            HasDerivAt.sub h1 h2
          have h_simp : cos x - (1 - (3 * x ^ 2) / 6) = cos x - 1 + x ^ 2 / 2 := by ring
          rw [h_simp] at h_sub
          simpa [f] using h_sub
        exact h_hasDeriv.deriv
      rw [hderiv]
      have hcos : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos
      linarith
  have hx_mem : x ∈ Set.Ici 0 := Set.mem_Ici.mpr hx
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (le_refl 0)
  have hineq := hmono h0_mem hx_mem hx
  rw [hf0] at hineq
  dsimp [f] at hineq
  linarith

@[blueprint (statement :=                                           )]
lemma x_sq_div_pi_ge_x_cube_div_six {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π/2) : x ^ 2 / π ≥ x ^ 3 / 6 := by
  have hπ_sq_lt_12 : π ^ 2 < 12 := by
    have hpos : 0 < π := pi_pos
    have hlt : π < 3.15 := pi_lt_d2
    have hsq : π ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
    have hsq' : (3.15 : ℝ) ^ 2 < 12 := by norm_num
    nlinarith
  have hπx_le_6 : π * x ≤ 6 := by
    nlinarith
  have h_nonneg_sq : 0 ≤ x ^ 2 := pow_two_nonneg x
  have h_nonneg_diff : 0 ≤ 6 - π * x := by linarith
  have h_nonneg_prod : 0 ≤ x ^ 2 * (6 - π * x) := mul_nonneg h_nonneg_sq h_nonneg_diff
  field_simp [pi_pos.ne.symm, (by norm_num : (6 : ℝ) ≠ 0)]
  nlinarith

@[blueprint (statement :=                                                 )]
lemma lower_bound_ineq_of_le_pi_div_two (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (π/2)) : (1 / π) * x * (π - x) ≤ sin x := by
  rcases hx with ⟨hx0, hx1⟩
  have hπ : π ≠ 0 := by positivity
  have h1 : x - x ^ 2 / π ≤ x - x ^ 3 / 6 := by
    have h := x_sq_div_pi_ge_x_cube_div_six hx0 hx1
    linarith
  have h2 : x - (x ^ 3) / 6 ≤ sin x := sin_ge_sub_cube x hx0
  calc
    (1 / π) * x * (π - x) = x - x ^ 2 / π := by
      field_simp [hπ]
    _ ≤ x - x ^ 3 / 6 := h1
    _ ≤ sin x := h2

@[blueprint (statement :=                                               )]
lemma lower_bound_ineq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) π) : (1 / π) * x * (π - x) ≤ sin x := by
  rcases hx with ⟨hx0, hxπ⟩
  by_cases h : x ≤ π/2
  · have hx_Icc : x ∈ Set.Icc (0 : ℝ) (π/2) := ⟨hx0, h⟩
    exact lower_bound_ineq_of_le_pi_div_two x hx_Icc
  · have hx_ge : π/2 ≤ x := by linarith
    set y := π - x with hy
    have hy0 : 0 ≤ y := by linarith
    have hy1 : y ≤ π/2 := by
      linarith
    have hy_Icc : y ∈ Set.Icc (0 : ℝ) (π/2) := ⟨hy0, hy1⟩
    have h_lemma := lower_bound_ineq_of_le_pi_div_two y hy_Icc
    calc
      (1 / π) * x * (π - x) = (1 / π) * (π - x) * x := by ring
      _ = (1 / π) * y * x := by rw [hy]
      _ = (1 / π) * y * (π - y) := by
        dsimp [y]
        ring
      _ ≤ sin y := h_lemma
      _ = sin (π - x) := by rw [hy]
      _ = sin x := by rw [Real.sin_pi_sub]

@[blueprint (statement :=                                                 )]
lemma upper_bound_ineq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) π) : sin x ≤ (4 / (π ^ 2)) * x * (π - x) := by
  rcases hx with ⟨hx0, hx1⟩

  have upper_bound_ineq_half (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ π / 2) : sin x ≤ (4 / (π ^ 2)) * x * (π - x) := by
    set f := fun x : ℝ => (4 / (π ^ 2)) * x * (π - x) - sin x with hf
    set f' := fun x : ℝ => (4 / (π ^ 2)) * (π - 2*x) - cos x with hf'
    set f'' := fun x : ℝ => -8 / (π ^ 2) + sin x with hf''
    have h_deriv_f (x : ℝ) : HasDerivAt f (f' x) x := by
      dsimp [f, f']
      set A := (4 / (π ^ 2)) with hA
      have h1 : HasDerivAt (fun y : ℝ => A * y) A x := hasDerivAt_const_mul (c := A) (x := x)
      have h2 : HasDerivAt (fun y : ℝ => π - y) (-1) x := by
        simpa using (hasDerivAt_const π (x := x)).sub (hasDerivAt_id (x := x))
      have hprod := h1.mul h2
      have h_sin : HasDerivAt sin (cos x) x := hasDerivAt_sin x
      have h := hprod.sub h_sin
      convert h using 1
      ring
    have h_deriv_f' (x : ℝ) : HasDerivAt f' (f'' x) x := by
      dsimp [f', f'']
      set A := (4 / (π ^ 2)) with hA
      have h1 : HasDerivAt (fun x : ℝ => A * (π - 2*x)) (A * (-2)) x := by
        have h_lin : HasDerivAt (fun x : ℝ => π - 2*x) (-2) x := by
          simpa using ((hasDerivAt_const π (x := x)).sub ((hasDerivAt_id (x := x)).const_mul (2 : ℝ)))
        have h_mul : HasDerivAt (fun y : ℝ => A * y) A (π - 2*x) := hasDerivAt_const_mul (c := A) (x := π - 2*x)
        have h_comp := HasDerivAt.comp x h_mul h_lin
        simpa [Function.comp] using h_comp
      have h2 : HasDerivAt (fun x : ℝ => -cos x) (sin x) x := by
        simpa using (hasDerivAt_cos x).neg
      have h := h1.add h2
      convert h using 1
      ring
    have hf0 : f 0 = 0 := by simp [f]
    have hf_half : f (π / 2) = 0 := by
      dsimp [f]
      rw [sin_pi_div_two]
      field_simp [Real.pi_pos.ne']
      ring
    have hf'_half : f' (π / 2) = 0 := by
      dsimp [f']
      rw [cos_pi_div_two]
      ring
    have hf'_pos_at_0 : f' 0 > 0 := by
      dsimp [f']
      simp [cos_zero]
      have hp : 0 < π := Real.pi_pos
      have h : π < 4 := Real.pi_lt_four
      have hdiv : 1 < 4 / π := (one_lt_div hp).mpr h
      have : (4 / (π ^ 2)) * π = 4 / π := by field_simp [hp.ne']
      rw [this]
      linarith
    have hf''_neg_at_0 : f'' 0 < 0 := by
      dsimp [f'']
      simp
      exact div_neg_of_neg_of_pos (by norm_num) (pow_pos Real.pi_pos 2)
    have hf''_pos_at_half : f'' (π / 2) > 0 := by
      dsimp [f'']
      rw [sin_pi_div_two]
      have h : 8 < π ^ 2 := by
        have h3 : 3 < π := Real.pi_gt_three
        nlinarith
      have hdiv : 8 / (π ^ 2) < 1 := (div_lt_one (pow_pos Real.pi_pos 2)).mpr h
      have htemp : 0 < 1 - 8 / (π ^ 2) := sub_pos.mpr hdiv
      have h_eq : -8 / (π ^ 2) + 1 = 1 - 8 / (π ^ 2) := by ring
      rw [h_eq]
      exact htemp
    have hf''_strictMono : StrictMonoOn f'' (Icc 0 (π/2)) := by
      dsimp [f'']
      have h_sin : StrictMonoOn sin (Icc 0 (π/2)) :=
        strictMonoOn_sin.mono (Set.Icc_subset_Icc (by linarith) (by linarith))
      have h := h_sin.add_const (-8 / (π ^ 2))
      simpa [add_comm] using h
    have hf_cont : Continuous f := by
      continuity

    by_cases h_nonneg : ∃ x ∈ Ioo 0 (π/2), f x < 0
    · obtain ⟨x0, hx0, hfx0⟩ := h_nonneg
      rcases hx0 with ⟨hx0l, hx0r⟩

      have h_pos : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < f t := by
        have h_slope : Filter.Tendsto (fun t : ℝ => t⁻¹ * (f t - f 0)) (nhdsWithin 0 (Ioi 0)) (nhds (f' 0)) := by
          simpa [add_zero, smul_eq_mul] using (h_deriv_f 0).tendsto_slope_zero_right
        have h_event : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 0 < t⁻¹ * (f t - f 0) :=
          h_slope.eventually (lt_mem_nhds hf'_pos_at_0)
        have h_mem : {t | 0 < t⁻¹ * (f t - f 0)} ∈ nhdsWithin 0 (Ioi 0) := by simpa
        rcases ((mem_nhdsGT_iff_exists_Ioo_subset' (by norm_num : (0:ℝ) < 1) (s := {t | 0 < t⁻¹ * (f t - f 0)})).mp h_mem) with ⟨u, hu, h_sub⟩
        refine ⟨u, hu, ?_⟩
        intro t ht
        have h := h_sub ht
        have ht_pos : 0 < t := ht.1
        have hpos : 0 < f t := by
          have hpos' : 0 < t⁻¹ * (f t - f 0) := h
          have h_mul : 0 < f t - f 0 := pos_of_mul_pos_right hpos' (by positivity)
          linarith
        exact hpos
      obtain ⟨δ, hδ, hfpos⟩ := h_pos

      let a := min δ x0 / 2
      have ha_pos : 0 < a := by
        have hmin : 0 < min δ x0 := lt_min hδ hx0l
        positivity
      have ha_lt_δ : a < δ := by
        have : a < min δ x0 := half_lt_self (lt_min hδ hx0l)
        linarith [min_le_left δ x0]
      have ha_lt_x0 : a < x0 := by
        have : a < min δ x0 := half_lt_self (lt_min hδ hx0l)
        linarith [min_le_right δ x0]
      have hfa_pos : 0 < f a := hfpos a ⟨by linarith, ha_lt_δ⟩

      have ha_le_x0 : a ≤ x0 := by linarith
      have h_zero_mem : (0 : ℝ) ∈ Ioo (f x0) (f a) := by
        constructor <;> linarith
      have h_image := intermediate_value_Ioo' ha_le_x0 hf_cont.continuousOn
      rcases h_image h_zero_mem with ⟨b, hb, hfb⟩

      have hb_pos : 0 < b := by linarith [ha_pos, hb.1]
      have hb_lt_half : b < π / 2 := by linarith [hb.2, hx0r]

      have h_rolle1 : ∃ c1 ∈ Ioo 0 b, f' c1 = 0 := by
        have h_cont_on1 : ContinuousOn f (Icc 0 b) := hf_cont.continuousOn
        have h_eq : f 0 = f b := by rw [hf0, hfb]
        have h_diff : ∀ x ∈ Ioo 0 b, HasDerivAt f (f' x) x := fun x hx => h_deriv_f x
        exact exists_hasDerivAt_eq_zero hb_pos h_cont_on1 h_eq h_diff
      have h_rolle2 : ∃ c2 ∈ Ioo b (π/2), f' c2 = 0 := by
        have h_cont_on2 : ContinuousOn f (Icc b (π/2)) := hf_cont.continuousOn
        have h_eq : f b = f (π / 2) := by rw [hfb, hf_half]
        have h_diff : ∀ x ∈ Ioo b (π/2), HasDerivAt f (f' x) x := fun x hx => h_deriv_f x
        exact exists_hasDerivAt_eq_zero hb_lt_half h_cont_on2 h_eq h_diff
      obtain ⟨c1, hc1, hf'c1⟩ := h_rolle1
      obtain ⟨c2, hc2, hf'c2⟩ := h_rolle2
      rcases hc1 with ⟨hc1l, hc1r⟩
      rcases hc2 with ⟨hc2l, hc2r⟩

      have hc1_lt_c2 : c1 < c2 := by linarith

      have hf'_cont_on : ContinuousOn f' (Icc 0 (π/2)) := by
        have h_cont_f' : Continuous f' := by continuity
        exact h_cont_f'.continuousOn
      have h_rolle3 : ∃ d1 ∈ Ioo c1 c2, f'' d1 = 0 := by
        have h_cont_on3 : ContinuousOn f' (Icc c1 c2) :=
          hf'_cont_on.mono (Icc_subset_Icc (by linarith) (by linarith))
        have h_eq3 : f' c1 = f' c2 := by rw [hf'c1, hf'c2]
        have h_diff3 : ∀ x ∈ Ioo c1 c2, HasDerivAt f' (f'' x) x := fun x hx => h_deriv_f' x
        exact exists_hasDerivAt_eq_zero hc1_lt_c2 h_cont_on3 h_eq3 h_diff3
      have h_rolle4 : ∃ d2 ∈ Ioo c2 (π/2), f'' d2 = 0 := by
        have h_cont_on4 : ContinuousOn f' (Icc c2 (π/2)) :=
          hf'_cont_on.mono (Icc_subset_Icc (by linarith) (by linarith))
        have h_eq4 : f' c2 = f' (π / 2) := by rw [hf'c2, hf'_half]
        have h_diff4 : ∀ x ∈ Ioo c2 (π/2), HasDerivAt f' (f'' x) x := fun x hx => h_deriv_f' x
        exact exists_hasDerivAt_eq_zero (by linarith) h_cont_on4 h_eq4 h_diff4
      obtain ⟨d1, hd1, hf''d1⟩ := h_rolle3
      obtain ⟨d2, hd2, hf''d2⟩ := h_rolle4
      rcases hd1 with ⟨hd1l, hd1r⟩
      rcases hd2 with ⟨hd2l, hd2r⟩

      have hd1_mem_Icc : d1 ∈ Icc 0 (π/2) := by
        constructor <;> linarith
      have hd2_mem_Icc : d2 ∈ Icc 0 (π/2) := by
        constructor <;> linarith
      have hd1_lt_d2 : d1 < d2 := by linarith

      have h_lt : f'' d1 < f'' d2 := hf''_strictMono hd1_mem_Icc hd2_mem_Icc hd1_lt_d2

      rw [hf''d1, hf''d2] at h_lt
      linarith
    ·

      rcases hx0.eq_or_lt with rfl | hx0'
      ·
        simp
      rcases hx1.eq_or_lt with rfl | hx1'
      ·
        have hsin : sin (π / 2) = 1 := sin_pi_div_two
        rw [hsin]
        have hRHS : (4 / (π ^ 2)) * (π / 2) * (π - π / 2) = 1 := by
          field_simp [Real.pi_pos.ne']
          ring
        rw [hRHS]
      · have hx_mem : x ∈ Ioo 0 (π/2) := ⟨hx0', hx1'⟩
        have hfx_nonneg : ¬ f x < 0 := by
          intro hneg
          apply h_nonneg
          exact ⟨x, hx_mem, hneg⟩
        have hfx : 0 ≤ f x := by linarith
        dsimp [f] at hfx
        linarith

  by_cases hx_half : x ≤ π / 2
  · exact upper_bound_ineq_half x hx0 hx_half
  · have hy : π - x ≤ π / 2 := by linarith
    have hy0 : 0 ≤ π - x := by linarith
    have h := upper_bound_ineq_half (π - x) hy0 hy
    rw [sin_pi_sub] at h
    simpa [mul_comm, mul_left_comm, mul_assoc, sub_sub, add_comm, sub_eq_add_neg] using h

@[blueprint (statement :=                                                                                  )]
lemma lower_bound_optimal (a' : ℝ) (ha' : ∀ x ∈ Set.Icc (0 : ℝ) π, a' * x * (π - x) ≤ sin x) : a' ≤ 1 / π := by
  by_contra! h
  have ha'pos : 0 < a' := by
    have hpos : 0 < (1 : ℝ)/π := by positivity
    linarith
  have h_one_div_lt_pi : 1 / a' < π := by
    have htemp := (one_div_lt_one_div ha'pos (by positivity : 0 < 1/π)).mpr h
    simpa [div_div] using htemp
  set x0 := (π - (1 / a')) / 2 with hx0def
  have hx0pos : 0 < x0 := by
    rw [hx0def]
    have hpos_diff : 0 < π - (1 / a') := by linarith
    exact div_pos hpos_diff (by norm_num : (0 : ℝ) < 2)
  have hx0_lt_pi : x0 < π := by
    rw [hx0def]
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hpos_div : 0 < 1 / a' := by positivity
    nlinarith [pi_pos]
  have hx0_Icc : x0 ∈ Set.Icc (0 : ℝ) π := by
    constructor <;> linarith
  have ha'_pi_gt_one : a' * π > 1 := by
    field_simp [pi_pos.ne.symm] at h
    nlinarith
  have hineq1 : a' * (π - x0) > 1 := by
    rw [hx0def]
    field_simp [ha'pos.ne.symm]
    nlinarith
  have hineq2 : a' * x0 * (π - x0) > x0 := by
    nlinarith
  have hsin_le : sin x0 ≤ x0 := (sin_lt hx0pos).le
  have hcontra := ha' x0 hx0_Icc
  nlinarith

@[blueprint (statement :=                                                                                    )]
lemma upper_bound_optimal (b' : ℝ) (hb' : ∀ x ∈ Set.Icc (0 : ℝ) π, sin x ≤ b' * x * (π - x)) : 4 / (π ^2) ≤ b' := by
  have h := hb' (π/2) (by constructor <;> nlinarith [pi_pos])
  rw [Real.sin_pi_div_two] at h
  have hRHS : b' * (π/2) * (π - π/2) = b' * (π ^ 2 / 4) := by ring
  rw [hRHS] at h
  field_simp [pi_pos.ne.symm] at h ⊢
  nlinarith

@[blueprint (statement :=                                                                                                                                                                           )]
theorem putnam_2025_a2 (a b : ℝ) : ((a, b) = putnam_2025_a2_solution) ↔ (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧ IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  constructor
  · intro h
    have ha : a = (1/π) := congrArg Prod.fst h
    have hb : b = (4/(π^2)) := congrArg Prod.snd h
    rw [ha, hb]
    constructor
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact lower_bound_ineq x hx
      · intro a' ha'
        exact lower_bound_optimal a' ha'
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact upper_bound_ineq x hx
      · intro b' hb'
        exact upper_bound_optimal b' hb'
  · intro h
    rcases h with ⟨⟨ha_mem, ha_greatest⟩, ⟨hb_mem, hb_least⟩⟩
    have ha_eq : a = 1/π := by
      apply le_antisymm (lower_bound_optimal a ha_mem) ?_
      have h1π_mem : (1/π) ∈ {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} := by
        intro x hx
        exact lower_bound_ineq x hx
      exact ha_greatest h1π_mem
    have hb_eq : b = 4/(π^2) := by
      apply le_antisymm ?_ (upper_bound_optimal b hb_mem)
      have h4π2_mem : (4/(π^2)) ∈ {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} := by
        intro x hx
        exact upper_bound_ineq x hx
      exact hb_least h4π2_mem
    rw [ha_eq, hb_eq]
