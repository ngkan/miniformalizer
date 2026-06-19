import Mathlib

open Real
open Set

noncomputable abbrev putnam_2025_a2_solution : ℝ × ℝ := (1 / π, 4 / (π ^ 2))

lemma sin_pi_div_two_add (x : ℝ) : sin (π/2 + x) = cos x := by
  rw [sin_add, sin_pi_div_two, cos_pi_div_two]; ring

lemma sin_ge_x_cos (x : ℝ) (hx0 : 0 < x) (hx2 : x < π/2) : x * cos x ≤ sin x := by
  have h := lt_tan hx0 hx2
  have hcos_pos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx2⟩
  rw [tan_eq_sin_div_cos] at h
  rw [lt_div_iff₀ hcos_pos] at h
  linarith

lemma g_nonpos (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ π/2) : t * sin t - 2*(1 - cos t) ≤ 0 := by
  set g := fun x : ℝ => x * sin x - 2*(1 - cos x)
  have hg0 : g 0 = 0 := by simp [g]
  have hdiff_g : Differentiable ℝ g := by
    dsimp [g]
    refine Differentiable.sub ?_ ?_
    · refine Differentiable.mul ?_ ?_
      · exact differentiable_id
      · exact differentiable_sin
    · refine (Differentiable.sub (differentiable_const 1) differentiable_cos).const_mul 2
  have hasDerivAt_g (x : ℝ) : HasDerivAt g (x*cos x - sin x) x := by
    dsimp [g]
    have h1 : HasDerivAt (fun x : ℝ => x * sin x) (sin x + x*cos x) x := by
      have := (hasDerivAt_id x).mul (hasDerivAt_sin x)
      simpa [add_comm] using this
    have h2 : HasDerivAt (fun x : ℝ => 2*(1 - cos x)) (2*sin x) x := by
      have h_inner : HasDerivAt (fun x : ℝ => 1 - cos x) (sin x) x := by
        have h := (hasDerivAt_const x 1).sub (hasDerivAt_cos x)
        have h_eq : ((fun x : ℝ => 1) - cos) = (fun x : ℝ => 1 - cos x) := by
          funext y; simp
        have h_eq' : (0 - (-sin x)) = sin x := by ring
        simpa [h_eq, h_eq'] using h
      have h2' := h_inner.const_mul 2
      simpa [mul_comm] using h2'
    have h : HasDerivAt (fun x : ℝ => x*sin x - 2*(1 - cos x)) ((sin x + x*cos x) - 2*sin x) x :=
      h1.sub h2
    have h_simp : (sin x + x*cos x) - 2*sin x = x*cos x - sin x := by ring
    simpa [h_simp] using h
  have hderiv_g (x : ℝ) : deriv g x = x*cos x - sin x := (hasDerivAt_g x).deriv
  set f := fun x => -g x with hf
  have hcont_g : Continuous g := hdiff_g.continuous
  have hdiff_f : DifferentiableOn ℝ f (Ioo 0 (π/2)) :=
    (hdiff_g.differentiableOn).neg
  have hdiff_f' : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) (π/2))) := by
    rw [interior_Icc]
    exact hdiff_f
  have hcont_f : ContinuousOn f (Icc 0 (π/2)) :=
    (hcont_g.continuousOn).neg
  have hderiv_f_nonneg (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (π/2)) : 0 ≤ deriv f x := by
    rcases hx with ⟨hx0, hx2⟩
    rw [hf]
    have h : deriv (fun x => -g x) x = sin x - x*cos x := by
      simpa [hderiv_g x] using deriv.neg (g := g) (x := x)
    rw [h]
    have hineq : x * cos x ≤ sin x := sin_ge_x_cos x (by linarith) (by linarith)
    linarith
  have hderiv_f_nonneg' (x : ℝ) (hx : x ∈ interior (Icc (0 : ℝ) (π/2))) : 0 ≤ deriv f x := by
    rw [interior_Icc] at hx
    exact hderiv_f_nonneg x hx
  have hπ2_nonneg : (0 : ℝ) ≤ π/2 := by linarith [pi_pos]
  have hmono_f : MonotoneOn f (Icc (0 : ℝ) (π/2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (π/2)) hcont_f hdiff_f' hderiv_f_nonneg'
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π/2) := by simp [hπ2_nonneg]
  have ht_mem : t ∈ Icc (0 : ℝ) (π/2) := ⟨ht0, ht2⟩
  have h0t : (0 : ℝ) ≤ t := ht0
  have hineq_f : f 0 ≤ f t := hmono_f h0_mem ht_mem h0t
  dsimp [f] at hineq_f
  rw [hg0, neg_zero] at hineq_f
  linarith

lemma hasDerivAt_f (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun x => (1 - cos x)/x^2) ((x*sin x - 2*(1 - cos x))/x^3) x := by
  have hN : HasDerivAt (fun x => 1 - cos x) (sin x) x := by
    have h := (hasDerivAt_const x 1).sub (hasDerivAt_cos x)
    have h_eq : ((fun x : ℝ => 1) - cos) = (fun x => 1 - cos x) := by
      funext y; simp
    have h_eq' : (0 - (-sin x)) = sin x := by ring
    simpa [h_eq, h_eq'] using h
  have hD : HasDerivAt (fun x => x^2) (2*x) x := by
    have h := hasDerivAt_pow 2 x
    simpa using h
  have hD_ne : x^2 ≠ 0 := pow_ne_zero 2 hx
  have h := hN.div hD hD_ne
  have h_simp : ((sin x) * x^2 - (1 - cos x)*(2*x)) / (x^2)^2 = (x*sin x - 2*(1 - cos x))/x^3 := by
    field_simp [hx]
  simpa [h_simp] using h

lemma cos_le_one_sub_four_div_pi_sq (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ π/2) : cos t ≤ 1 - (4 / π^2) * t^2 := by
  by_cases ht0' : t = 0
  · subst t; simp
  · have hpos : 0 < t := by
      by_contra! hnot
      have h_eq : t = 0 := le_antisymm hnot ht0
      exact ht0' h_eq
    by_cases hlt : t < π/2
    · set f := fun x : ℝ => (1 - cos x) / x^2 with hf
      have hf_cont : ContinuousOn f (Icc t (π/2)) := by
        dsimp [f]
        have h_cont_num : ContinuousOn (fun x => 1 - cos x) (Icc t (π/2)) :=
          (continuous_const.sub continuous_cos).continuousOn
        have h_cont_den : ContinuousOn (fun x => x^2) (Icc t (π/2)) :=
          (continuous_pow 2).continuousOn
        have h_den_ne : ∀ x ∈ Icc t (π/2), x^2 ≠ 0 := by
          intro x hx
          rcases hx with ⟨hx1, hx2⟩
          apply pow_ne_zero 2
          linarith
        exact h_cont_num.div h_cont_den h_den_ne
      have hf_diff : DifferentiableOn ℝ f (Ioo t (π/2)) := by
        intro x hx
        rcases hx with ⟨hx1, hx2⟩
        have hx_ne : x ≠ 0 := by linarith
        exact (hasDerivAt_f x hx_ne).differentiableAt.differentiableWithinAt
      have h_a_lt_b : t < π/2 := hlt
      rcases exists_deriv_eq_slope f h_a_lt_b hf_cont hf_diff with ⟨c, ⟨hc1, hc2⟩, hderiv⟩
      have hc_ne : c ≠ 0 := by linarith
      have hhasderiv : HasDerivAt f ((c*sin c - 2*(1 - cos c))/c^3) c := hasDerivAt_f c hc_ne
      have hderiv_f_c : deriv f c = (c*sin c - 2*(1 - cos c))/c^3 := hhasderiv.deriv
      have hg_nonpos : c*sin c - 2*(1 - cos c) ≤ 0 := g_nonpos c (by linarith) (by linarith)
      have hpos_c3 : 0 < c^3 := pow_pos (by linarith) 3
      have h_deriv_nonpos : deriv f c ≤ 0 := by
        rw [hderiv_f_c]
        exact div_nonpos_of_nonpos_of_nonneg hg_nonpos hpos_c3.le
      have hpos_diff : 0 < π/2 - t := by linarith
      have hpos_diff_ne : π/2 - t ≠ 0 := by linarith
      have h_eq' : f (π/2) - f t = deriv f c * (π/2 - t) :=
        ((div_eq_iff hpos_diff_ne).mp hderiv.symm)
      have h_diff_nonpos : f (π/2) - f t ≤ 0 := by
        nlinarith
      have h_f_ineq' : f (π/2) ≤ f t := by linarith
      have h_f_pi_div_two : f (π/2) = 4 / π^2 := by
        dsimp [f]
        have hcos : cos (π/2) = 0 := cos_pi_div_two
        field_simp [pi_pos.ne']
        rw [hcos]
        ring
      rw [h_f_pi_div_two] at h_f_ineq'
      dsimp [f] at h_f_ineq'
      have h_ineq : 1 - cos t ≥ (4 / π^2) * t^2 := by
        calc
          1 - cos t = ((1 - cos t)/t^2)*t^2 := by field_simp [hpos.ne']
          _ ≥ (4/π^2)*t^2 := mul_le_mul_of_nonneg_right h_f_ineq' (by positivity)
      linarith
    · have heq : t = π/2 := by linarith
      subst heq
      have hcos : cos (π/2) = 0 := cos_pi_div_two
      have hsq : (π/2)^2 = π^2/4 := by ring
      simp [hcos, hsq]

lemma sin_le_mul_self_div_pi_sq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) π) : sin x ≤ (4/π^2) * x * (π - x) := by
  rcases hx with ⟨hx0, hxπ⟩
  by_cases hx_half : x ≤ π/2
  · set t := π/2 - x with ht_def
    have ht0 : 0 ≤ t := by
      dsimp [t]
      linarith
    have ht2 : t ≤ π/2 := by
      dsimp [t]
      linarith
    have hsin : sin x = cos t := by
      dsimp [t]
      rw [← cos_pi_div_two_sub]
    have h_expr : (4/π^2)*x*(π-x) = 1 - (4/π^2)*t^2 := by
      dsimp [t]
      field_simp
      ring
    rw [hsin, h_expr]
    exact cos_le_one_sub_four_div_pi_sq t ht0 ht2
  · set t := x - π/2 with ht_def
    have ht0 : 0 ≤ t := by
      dsimp [t]
      linarith
    have ht2 : t ≤ π/2 := by
      dsimp [t]
      linarith
    have hsin : sin x = cos t := by
      have hx_eq : x = π/2 + (x - π/2) := by ring
      have htemp : sin x = sin (π/2 + (x - π/2)) := congrArg sin hx_eq
      rw [sin_pi_div_two_add] at htemp
      dsimp [t] at htemp ⊢
      exact htemp
    have h_expr : (4/π^2)*x*(π-x) = 1 - (4/π^2)*t^2 := by
      dsimp [t]
      field_simp
      ring
    rw [hsin, h_expr]
    exact cos_le_one_sub_four_div_pi_sq t ht0 ht2

lemma sin_ge_sub_x_cube (x : ℝ) (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  set q := fun x : ℝ => sin x - x + x^3/6
  have hq0 : q 0 = 0 := by simp [q]
  have hasDerivAt_q (x : ℝ) : HasDerivAt q (cos x - 1 + x^2/2) x := by
    dsimp [q]
    have hsin : HasDerivAt sin (cos x) x := hasDerivAt_sin x
    have hid : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have hcube : HasDerivAt (fun x : ℝ => x^3/6) (x^2/2) x := by
      have h := (hasDerivAt_pow 3 x).mul_const (1/6 : ℝ)
      convert h using 1
      · ext y; simp [div_eq_mul_inv]
      · ring
    set F := hsin.add (hid.neg.add hcube) with hF
    convert F using 1
    · ext y; simp [sub_eq_add_neg, add_assoc]
    · ring
  have hderiv (x : ℝ) : deriv q x = cos x - 1 + x^2/2 := (hasDerivAt_q x).deriv
  have hderiv_nonneg (x : ℝ) : 0 ≤ deriv q x := by
    rw [hderiv x]
    have hcos : 1 - x^2/2 ≤ cos x := one_sub_sq_div_two_le_cos
    linarith
  have hdiff_q : Differentiable ℝ q := by
    dsimp [q]
    refine Differentiable.add ?_ ?_
    · refine Differentiable.sub ?_ ?_
      · exact differentiable_sin
      · exact differentiable_id
    · exact (differentiable_pow 3).div (differentiable_const 6) (by norm_num)
  have hq_mono : Monotone q :=
    monotone_of_deriv_nonneg hdiff_q hderiv_nonneg
  have hqx : q 0 ≤ q x := hq_mono hx
  dsimp [q] at hqx
  simp at hqx
  linarith

lemma sin_ge_mul_self_div_pi_of_x_le_pi_div_two (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ π/2) : (1/π) * x * (π - x) ≤ sin x := by
  by_cases hx0' : x = 0
  · subst x; simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
    have hx_le_6divπ : x ≤ 6/π := by
      have h_pi_div_two_le_6_div_pi : π/2 ≤ 6/π := by
        have hπsq_lt_12 : π^2 < 12 := by
          have hπpos : 0 < π := pi_pos
          have hπlt : π < 3.15 := pi_lt_d2
          nlinarith
        field_simp
        nlinarith [pi_pos]
      linarith
    have hsin_ge := sin_ge_sub_x_cube x hx0

    have hineq : (1/π) * x * (π - x) ≤ x - x^3/6 := by
      have hπpos : 0 < π := pi_pos
      have hxπ : x*π ≤ 6 := by
        calc
          x*π ≤ (6/π)*π := mul_le_mul_of_nonneg_right hx_le_6divπ (by positivity)
          _ = 6 := by field_simp [hπpos.ne']
      have hineq_mul : x*(π - x) ≤ π*x - (π*x^3)/6 := by
        have h_diff : (π*x - (π*x^3)/6) - (x*(π - x)) = x^2*(1 - (π*x)/6) := by ring
        have h_nonneg_diff : 0 ≤ (π*x - (π*x^3)/6) - (x*(π - x)) := by
          rw [h_diff]
          have hx2_nonneg : 0 ≤ x^2 := by positivity
          have h_factor : 0 ≤ 1 - (π*x)/6 := by linarith
          exact mul_nonneg hx2_nonneg h_factor
        linarith
      calc
        (1/π) * x * (π - x) = (x*(π - x))/π := by ring
        _ ≤ (π*x - (π*x^3)/6)/π := div_le_div_of_nonneg_right hineq_mul (by positivity)
        _ = x - x^3/6 := by field_simp
    linarith

lemma sin_ge_mul_self_div_pi (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) π) : (1/π) * x * (π - x) ≤ sin x := by
  rcases hx with ⟨hx0, hxπ⟩
  by_cases hx_half : x ≤ π/2
  · exact sin_ge_mul_self_div_pi_of_x_le_pi_div_two x hx0 hx_half
  · set y := π - x
    have hy0 : 0 ≤ y := by linarith
    have hy_half : y ≤ π/2 := by linarith
    have h := sin_ge_mul_self_div_pi_of_x_le_pi_div_two y hy0 hy_half

    have h_sin : sin y = sin x := by
      rw [sin_sub, sin_pi, cos_pi]; ring
    have h_expr : (1/π) * x * (π - x) = (1/π) * y * (π - y) := by
      dsimp [y]; ring
    rw [h_expr, ← h_sin]
    exact h

lemma a_max (a' : ℝ) (h : ∀ x ∈ Set.Icc (0 : ℝ) π, a' * x * (π - x) ≤ sin x) : a' ≤ 1/π := by
  by_contra! hgt

  have hpos_a' : 0 < a' := by
    have hpos_one_div_pi : 0 < 1/π := div_pos (by norm_num) pi_pos
    linarith
  have htemp : a'*π > 1 := by
    calc
      a'*π > (1/π)*π := mul_lt_mul_of_pos_right hgt pi_pos
      _ = 1 := by field_simp [pi_pos.ne']
  have h_inv : 1/a' < π := by
    field_simp [hpos_a'.ne']
    nlinarith
  set x := (π - 1/a')/2 with hx_def
  have hx_pos : 0 < x := by
    dsimp [x]
    have : 0 < π - 1/a' := by linarith
    positivity
  have hx_le_π : x ≤ π := by
    dsimp [x]
    have h1 : π - 1/a' ≤ π := by
      have h_nonneg : 0 ≤ 1/a' := by positivity
      linarith
    have h2 : (π - 1/a')/2 ≤ π/2 := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : π/2 ≤ π := by linarith [pi_pos]
    linarith
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) π := ⟨by linarith, hx_le_π⟩
  have hineq1 : a' * (π - x) > 1 := by
    dsimp [x]
    field_simp [hpos_a'.ne']
    nlinarith
  have hineq2 : a' * x * (π - x) > x := by
    calc
      a' * x * (π - x) = x * (a' * (π - x)) := by ring
      _ > x * 1 := mul_lt_mul_of_pos_left hineq1 hx_pos
      _ = x := by ring
  have h_sin_lt_x : sin x < x := sin_lt hx_pos
  have h_contra := h x hx_Icc
  linarith

lemma b_min (b' : ℝ) (h : ∀ x ∈ Set.Icc (0 : ℝ) π, sin x ≤ b' * x * (π - x)) : 4/π^2 ≤ b' := by
  by_contra! hlt

  have hx : π/2 ∈ Set.Icc (0 : ℝ) π := by
    have h0 : 0 ≤ π/2 := by linarith [pi_pos]
    have hπ : π/2 ≤ π := by linarith
    exact ⟨h0, hπ⟩
  have h_sin : sin (π/2) = 1 := sin_pi_div_two
  have h_rhs : b' * (π/2) * (π - π/2) = b' * (π^2/4) := by ring
  have hpos : 0 < π^2/4 := by positivity
  have h_lt' : b' * (π^2/4) < 1 := by
    calc
      b' * (π^2/4) < (4/π^2) * (π^2/4) := mul_lt_mul_of_pos_right hlt hpos
      _ = 1 := by field_simp [pi_pos.ne']
  have h_contra := h (π/2) hx
  rw [h_sin, h_rhs] at h_contra
  linarith

theorem putnam_2025_a2 (a b : ℝ) :
  ((a, b) = putnam_2025_a2_solution) ↔
  (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
   IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  constructor
  · intro h

    have ha : a = (1/π) := by
      have := congr_arg Prod.fst h
      simpa [putnam_2025_a2_solution] using this
    have hb : b = (4/π^2) := by
      have := congr_arg Prod.snd h
      simpa [putnam_2025_a2_solution] using this
    subst ha; subst hb
    constructor
    ·
      constructor
      ·
        intro x hx
        exact sin_ge_mul_self_div_pi x hx
      ·
        intro y hy

        exact a_max y hy
    ·
      constructor
      · intro x hx
        exact sin_le_mul_self_div_pi_sq x hx
      · intro y hy
        exact b_min y hy
  · intro h
    rcases h with ⟨hga, hlb⟩
    rcases hga with ⟨ha_mem, ha_greatest⟩
    rcases hlb with ⟨hb_mem, hb_least⟩

    have h_1divπ_mem : (1/π) ∈ {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} := by
      intro x hx; simpa using sin_ge_mul_self_div_pi x hx
    have ha_eq : a = 1/π := by
      apply le_antisymm
      ·
        apply a_max a

        exact ha_mem
      ·

        have h := ha_greatest h_1divπ_mem

        exact h
    have h_4divπsq_mem : (4/π^2) ∈ {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} := by
      intro x hx; exact sin_le_mul_self_div_pi_sq x hx
    have hb_eq : b = 4/π^2 := by
      apply le_antisymm
      ·

        have h := hb_least h_4divπsq_mem

        exact h
      ·

        apply b_min b

        exact hb_mem

    rw [ha_eq, hb_eq]