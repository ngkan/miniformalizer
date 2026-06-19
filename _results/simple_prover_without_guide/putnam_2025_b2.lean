import Mathlib

open Set Real MeasureTheory Interval

theorem putnam_2025_b2
    (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_mono : StrictMonoOn f (Icc 0 1))
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    (∫ x in (0:ℝ)..1, x * f x) / (∫ x in (0:ℝ)..1, f x) <
    (∫ x in (0:ℝ)..1, x * (f x) ^ 2) / (∫ x in (0:ℝ)..1, (f x) ^ 2) := by
  have h01 : (0:ℝ) < 1 := by norm_num
  have h0_le_1 : (0:ℝ) ≤ 1 := by norm_num
  have h0mem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl 0, h0_le_1⟩
  have h1mem : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨h0_le_1, le_refl 1⟩
  have hf1_pos : 0 < f 1 := by
    have hf0_nonneg : 0 ≤ f 0 := hf_nonneg 0 h0mem
    have h_lt : f 0 < f 1 := hf_mono h0mem h1mem h01
    linarith
  have hA_pos : 0 < ∫ x in (0:ℝ)..1, f x := by
    apply intervalIntegral.integral_pos h01 hf_cont ?_ ?_
    · intro x hx
      have : x ∈ Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self hx
      exact hf_nonneg x this
    · exact ⟨1, h1mem, hf1_pos⟩
  have hC_pos : 0 < ∫ x in (0:ℝ)..1, (f x)^2 := by
    apply intervalIntegral.integral_pos h01 (hf_cont.pow 2) ?_ ?_
    · intro x hx
      have : x ∈ Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self hx
      have hfx_nonneg : 0 ≤ f x := hf_nonneg x this
      nlinarith [sq_nonneg (f x)]
    · exact ⟨1, h1mem, by nlinarith⟩
  rw [div_lt_div_iff₀ hA_pos hC_pos]
  set A := ∫ x in (0:ℝ)..1, f x with hA_def
  set B := ∫ x in (0:ℝ)..1, x * f x with hB_def
  set C := ∫ x in (0:ℝ)..1, (f x) ^ 2 with hC_def
  set D := ∫ x in (0:ℝ)..1, x * (f x) ^ 2 with hD_def

  set F := fun t : ℝ => ∫ x in (0:ℝ)..t, f x with hF_def
  set G := fun t : ℝ => ∫ x in (0:ℝ)..t, (f x)^2 with hG_def
  set K := fun t : ℝ => ∫ x in (0:ℝ)..t, x * f x with hK_def
  set L := fun t : ℝ => ∫ x in (0:ℝ)..t, x * (f x)^2 with hL_def

  have hasDerivAt_integral (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Icc 0 1)) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun u => ∫ x in (0:ℝ)..u, g x) (g t) t := by
    rcases ht with ⟨ht0, ht1⟩
    have h_cont_at : ContinuousAt g t := by
      apply hg_cont.continuousAt
      rw [mem_nhds_iff]
      refine ⟨Ioo (0:ℝ) 1, Ioo_subset_Icc_self, isOpen_Ioo, ⟨ht0, ht1⟩⟩
    have h_cont_on_Ioo : ∀ x ∈ Ioo (0:ℝ) 1, ContinuousAt g x := by
      intro x hx
      apply hg_cont.continuousAt
      rw [mem_nhds_iff]
      refine ⟨Ioo (0:ℝ) 1, Ioo_subset_Icc_self, isOpen_Ioo, hx⟩
    have h_int : IntervalIntegrable g volume 0 t := by
      have h_cont : ContinuousOn g (Set.uIcc (0:ℝ) t) := by
        have : Set.uIcc (0:ℝ) t = Set.Icc (0:ℝ) t := Set.uIcc_of_le (by linarith)
        rw [this]
        exact hg_cont.mono (Set.Icc_subset_Icc (le_refl 0) (by linarith))
      exact h_cont.intervalIntegrable
    have h_meas : StronglyMeasurableAtFilter g (nhds t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo h_cont_on_Ioo t ⟨ht0, ht1⟩
    exact intervalIntegral.integral_hasDerivAt_right h_int h_meas h_cont_at

  have hf_pos_on_Ioo : ∀ x ∈ Ioo (0:ℝ) 1, 0 < f x := by
    intro x hx
    rcases hx with ⟨hx0, hx1⟩
    have h_lt : f 0 < f x := hf_mono h0mem (⟨by linarith, by linarith⟩ : x ∈ Icc (0:ℝ) 1) hx0
    have hf0_nonneg : 0 ≤ f 0 := hf_nonneg 0 h0mem
    linarith

  have h_G_lt_f_F : ∀ t ∈ Ioo (0:ℝ) 1, G t < f t * F t := by
    intro t ht
    rcases ht with ⟨ht0, ht1⟩
    have ht_mem : t ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    set φ := fun x : ℝ => (f x)^2 - f t * f x with hφ_def
    have h_φ_nonpos : ∀ x ∈ Ioc (0:ℝ) t, φ x ≤ 0 := by
      intro x hx
      rcases hx with ⟨hx0, hx1⟩
      have hx_mem : x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have hfx_nonneg : 0 ≤ f x := hf_nonneg x hx_mem
      have hfx_le_ft : f x ≤ f t := by
        have hx_le_t : x ≤ t := hx1
        exact ((hf_mono.le_iff_le hx_mem ht_mem).2 hx_le_t)
      dsimp [φ]
      nlinarith
    have h_exists_lt : ∃ c ∈ Icc (0:ℝ) t, φ c < 0 := by
      have hc_pos : 0 < f (t/2) := hf_pos_on_Ioo (t/2) ⟨by linarith, by linarith⟩
      have hc_lt : f (t/2) < f t := hf_mono
        (⟨by linarith, by linarith⟩ : t/2 ∈ Icc (0:ℝ) 1) ht_mem (by linarith)
      refine ⟨t/2, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp [φ]
      nlinarith
    have h_φ_cont : ContinuousOn φ (Icc (0:ℝ) t) := by
      have h_cont_on : ContinuousOn f (Icc (0:ℝ) t) :=
        hf_cont.mono (Set.Icc_subset_Icc (le_refl 0) (by linarith))
      exact (h_cont_on.pow 2).sub (ContinuousOn.const_mul h_cont_on (f t))
    have h_int_f : IntervalIntegrable f volume 0 t := by
      have h_cont : ContinuousOn f (Set.uIcc (0:ℝ) t) := by
        have : Set.uIcc (0:ℝ) t = Set.Icc (0:ℝ) t := Set.uIcc_of_le (by linarith)
        rw [this]
        exact hf_cont.mono (Set.Icc_subset_Icc (le_refl 0) (by linarith))
      exact h_cont.intervalIntegrable
    have h_int_f2 : IntervalIntegrable (fun x => (f x)^2) volume 0 t := by
      have h_cont : ContinuousOn (fun x => (f x)^2) (Set.uIcc (0:ℝ) t) := by
        have : Set.uIcc (0:ℝ) t = Set.Icc (0:ℝ) t := Set.uIcc_of_le (by linarith)
        rw [this]
        apply (hf_cont.mono (Set.Icc_subset_Icc (le_refl 0) (by linarith))).pow 2
      exact h_cont.intervalIntegrable
    have h_int_lt : (∫ x in (0:ℝ)..t, φ x) < (∫ x in (0:ℝ)..t, (0 : ℝ)) := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        ht0 h_φ_cont continuousOn_const h_φ_nonpos h_exists_lt
    simp at h_int_lt
    have h_int_φ : (∫ x in (0:ℝ)..t, φ x) = G t - f t * F t := by
      dsimp [φ, G, F]
      rw [intervalIntegral.integral_sub h_int_f2 (h_int_f.const_mul (f t))]
      rw [intervalIntegral.integral_const_mul (f t) f]
    rw [h_int_φ] at h_int_lt
    linarith

  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have h_int : MeasureTheory.IntegrableOn f (Set.uIcc (0 : ℝ) 1) volume := by
      have h_cont : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hf_cont
      exact h_cont.integrableOn_compact isCompact_Icc
    have h := intervalIntegral.continuousOn_primitive_interval h_int
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h

  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have h_int : MeasureTheory.IntegrableOn f (Set.uIcc (0 : ℝ) 1) volume := by
      have h_cont : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hf_cont
      exact h_cont.integrableOn_compact isCompact_Icc
    have h := intervalIntegral.continuousOn_primitive_interval h_int
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have h_int : MeasureTheory.IntegrableOn (fun x => (f x)^2) (Set.uIcc (0 : ℝ) 1) volume := by
      have h_cont : ContinuousOn (fun x => (f x)^2) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hf_cont.pow 2
      exact h_cont.integrableOn_compact isCompact_Icc
    have h := intervalIntegral.continuousOn_primitive_interval h_int
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
  have hK_cont : ContinuousOn K (Icc 0 1) := by
    have h_int : MeasureTheory.IntegrableOn (fun x => x * f x) (Set.uIcc (0 : ℝ) 1) volume := by
      have h_cont : ContinuousOn (fun x => x * f x) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (continuous_id.continuousOn.mul hf_cont)
      exact h_cont.integrableOn_compact isCompact_Icc
    have h := intervalIntegral.continuousOn_primitive_interval h_int
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
  have hL_cont : ContinuousOn L (Icc 0 1) := by
    have h_int : MeasureTheory.IntegrableOn (fun x => x * (f x)^2) (Set.uIcc (0 : ℝ) 1) volume := by
      have h_cont : ContinuousOn (fun x => x * (f x)^2) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (continuous_id.continuousOn.mul (hf_cont.pow 2))
      exact h_cont.integrableOn_compact isCompact_Icc
    have h := intervalIntegral.continuousOn_primitive_interval h_int
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h

  have hF_pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < F t := by
    intro t ht
    rcases ht with ⟨ht0, ht1⟩
    apply intervalIntegral.integral_pos ht0
    · exact hf_cont.mono (Set.Icc_subset_Icc (le_refl 0) (by linarith))
    · intro x hx
      rcases hx with ⟨hx0, hx1⟩
      have hx_mem : x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      exact hf_nonneg x hx_mem
    · refine ⟨t/2, ⟨by linarith, by linarith⟩, hf_pos_on_Ioo (t/2) ⟨by linarith, by linarith⟩⟩

  have hF_diff : DifferentiableOn ℝ F (Ioo 0 1) := by
    intro x hx
    have h_hasDeriv : HasDerivAt F (f x) x := hasDerivAt_integral f hf_cont x hx
    exact h_hasDeriv.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℝ G (Ioo 0 1) := by
    intro x hx
    have h_hasDeriv : HasDerivAt G ((f x)^2) x := hasDerivAt_integral (fun x => (f x)^2) (hf_cont.pow 2) x hx
    exact h_hasDeriv.differentiableAt.differentiableWithinAt

  have h_int_F_int : IntervalIntegrable F volume 0 1 := by
    have h_cont_uIcc : ContinuousOn F (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hF_cont
    exact h_cont_uIcc.intervalIntegrable
  have h_int_G_int : IntervalIntegrable G volume 0 1 := by
    have h_cont_uIcc : ContinuousOn G (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hG_cont
    exact h_cont_uIcc.intervalIntegrable

  set H := fun t : ℝ => C * F t - A * G t with hH_def
  have hH_pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < H t := by
    intro t ht
    rcases ht with ⟨ht0, ht1⟩
    have hF_pos_Icc : ∀ x ∈ Icc t 1, 0 < F x := by
      intro x hx
      rcases hx with ⟨hx0, hx1⟩
      by_cases hx1_lt : x < 1
      · have hx_pos : 0 < x := by linarith
        have hx_mem : x ∈ Ioo (0:ℝ) 1 := ⟨hx_pos, hx1_lt⟩
        exact hF_pos x hx_mem
      · have hx_eq1 : x = 1 := by linarith
        subst x
        dsimp [F, A]
        exact hA_pos
    set R := fun x : ℝ => G x / F x with hR_def
    have hR_cont : ContinuousOn R (Icc t 1) := by
      have hF_ne : ∀ x ∈ Icc t 1, F x ≠ 0 := fun x hx => by linarith [hF_pos_Icc x hx]
      have hF_cont_t : ContinuousOn F (Icc t 1) := hF_cont.mono (Set.Icc_subset_Icc (by linarith) (le_refl 1))
      have hG_cont_t : ContinuousOn G (Icc t 1) := hG_cont.mono (Set.Icc_subset_Icc (by linarith) (le_refl 1))
      exact (hG_cont_t.div hF_cont_t hF_ne)
    have hR_diff : DifferentiableOn ℝ R (Ioo t 1) := by
      intro x hx
      rcases hx with ⟨hx0, hx1⟩
      have hx_pos : 0 < x := by linarith
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx_pos, hx1⟩
      have hF_pos_x : 0 < F x := hF_pos x hx'
      have hF_deriv : HasDerivAt F (f x) x := hasDerivAt_integral f hf_cont x hx'
      have hG_deriv : HasDerivAt G ((f x)^2) x := hasDerivAt_integral (fun x => (f x)^2) (hf_cont.pow 2) x hx'
      have h_deriv : HasDerivAt R (((f x)^2 * F x - G x * f x) / (F x)^2) x :=
        (hG_deriv.div hF_deriv hF_pos_x.ne.symm)
      exact h_deriv.differentiableAt.differentiableWithinAt
    have h_deriv_pos : ∀ x ∈ Ioo t 1, 0 < deriv R x := by
      intro x hx
      rcases hx with ⟨hx0, hx1⟩
      have hx_pos : 0 < x := by linarith
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx_pos, hx1⟩
      have hF_pos_x : 0 < F x := hF_pos x hx'
      have hG_lt_fF : G x < f x * F x := h_G_lt_f_F x hx'
      have hF_deriv : HasDerivAt F (f x) x := hasDerivAt_integral f hf_cont x hx'
      have hG_deriv : HasDerivAt G ((f x)^2) x := hasDerivAt_integral (fun x => (f x)^2) (hf_cont.pow 2) x hx'
      have h_deriv : HasDerivAt R (((f x)^2 * F x - G x * f x) / (F x)^2) x :=
        (hG_deriv.div hF_deriv hF_pos_x.ne.symm)
      have h_deriv_eq : deriv R x = ((f x)^2 * F x - G x * f x) / (F x)^2 := h_deriv.deriv
      rw [h_deriv_eq]
      have h_num_pos : 0 < (f x)^2 * F x - G x * f x := by
        have h_eq : (f x)^2 * F x - G x * f x = f x * (f x * F x - G x) := by ring
        rw [h_eq]
        have h_fx_pos : 0 < f x := hf_pos_on_Ioo x hx'
        have h_pos_inner : 0 < f x * F x - G x := by linarith
        nlinarith
      have h_den_pos : 0 < (F x)^2 := pow_pos hF_pos_x 2
      exact div_pos h_num_pos h_den_pos
    have hlt : t < 1 := ht1
    rcases exists_deriv_eq_slope R hlt hR_cont hR_diff with ⟨c, hc, h_eq⟩
    rcases hc with ⟨hc1, hc2⟩
    have hc_mem : c ∈ Ioo t 1 := ⟨hc1, hc2⟩
    have h_deriv_pos_c : 0 < deriv R c := h_deriv_pos c hc_mem
    have h_denom_pos : 0 < 1 - t := by linarith
    have h_pos : 0 < (R 1 - R t) / (1 - t) := by
      rwa [← h_eq]
    have h_num_pos : 0 < R 1 - R t := by
      have h := (div_pos_iff.mp h_pos)
      rcases h with (⟨hnum, hden⟩ | ⟨hnum, hden⟩)
      · exact hnum
      · exfalso; linarith
    have hR1 : R 1 = C / A := by dsimp [R, G, F, C, A]
    have hRt : R t = G t / F t := rfl
    rw [hR1, hRt] at h_num_pos
    have hF_pos_t : 0 < F t := hF_pos_Icc t ⟨le_refl t, ht1.le⟩
    have h_lt : G t / F t < C / A := by linarith
    have h_mul : G t * A < C * F t := by
      apply (div_lt_div_iff₀ hF_pos_t hA_pos).mp
      exact h_lt
    dsimp [H]
    nlinarith

  have hH_cont : ContinuousOn H (Icc 0 1) := by
    dsimp [H]
    apply ContinuousOn.sub (ContinuousOn.const_mul hF_cont C) (ContinuousOn.const_mul hG_cont A)
  have h_int_pos : 0 < ∫ t in (0:ℝ)..1, H t := by
    apply intervalIntegral.integral_pos h01 hH_cont ?_ ?_
    · intro x hx
      rcases hx with ⟨hx0, hx1⟩
      by_cases hx1_lt : x < 1
      · have hpos := hH_pos x ⟨hx0, hx1_lt⟩
        linarith
      · have hx_eq1 : x = 1 := by linarith
        subst x
        dsimp [H, F, G, A, C]
        simp [mul_comm]
    · have hpos : 0 < H (1/2) := hH_pos (1/2) ⟨by norm_num, by norm_num⟩
      exact ⟨1/2, ⟨by norm_num, by norm_num⟩, hpos⟩

  have h_int_F : (∫ t in (0:ℝ)..1, F t) = A - B := by
    set Φ := fun t : ℝ => t * F t - K t with hΦ_def
    have h_deriv_Φ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt Φ (F x) x := by
      intro x hx
      have hF' : HasDerivAt F (f x) x := hasDerivAt_integral f hf_cont x hx
      have hK' : HasDerivAt K (x * f x) x := hasDerivAt_integral (fun x => x * f x)
        (by exact (continuous_id.continuousOn.mul hf_cont)) x hx
      have h_deriv_mul : HasDerivAt (fun t => t * F t) (F x + x * f x) x := by
        simpa [one_mul] using (hasDerivAt_id x).mul hF'
      dsimp [Φ]
      simpa [add_sub_cancel_right] using h_deriv_mul.sub hK'
    have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
      dsimp [Φ]
      apply ContinuousOn.sub (ContinuousOn.mul continuous_id.continuousOn hF_cont) hK_cont
    have h_integral_eq : (∫ t in (0:ℝ)..1, F t) = Φ 1 - Φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hΦ_cont h_deriv_Φ h_int_F_int
    have hΦ1 : Φ 1 = A - B := by
      dsimp [Φ, F, K, A, B]
      simp
    have hΦ0 : Φ 0 = 0 := by
      dsimp [Φ, F, K]
      simp
    rw [h_integral_eq, hΦ1, hΦ0, sub_zero]
  have h_int_G : (∫ t in (0:ℝ)..1, G t) = C - D := by
    set Ψ := fun t : ℝ => t * G t - L t with hΨ_def
    have h_deriv_Ψ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt Ψ (G x) x := by
      intro x hx
      have hG' : HasDerivAt G ((f x)^2) x := hasDerivAt_integral (fun x => (f x)^2) (hf_cont.pow 2) x hx
      have hL' : HasDerivAt L (x * (f x)^2) x := hasDerivAt_integral (fun x => x * (f x)^2)
        (by exact (continuous_id.continuousOn.mul (hf_cont.pow 2))) x hx
      have h_deriv_mul : HasDerivAt (fun t => t * G t) (G x + x * (f x)^2) x := by
        simpa [one_mul] using (hasDerivAt_id x).mul hG'
      dsimp [Ψ]
      simpa [add_sub_cancel_right] using h_deriv_mul.sub hL'
    have hΨ_cont : ContinuousOn Ψ (Icc 0 1) := by
      dsimp [Ψ]
      apply ContinuousOn.sub (ContinuousOn.mul continuous_id.continuousOn hG_cont) hL_cont
    have h_integral_eq : (∫ t in (0:ℝ)..1, G t) = Ψ 1 - Ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hΨ_cont h_deriv_Ψ h_int_G_int
    have hΨ1 : Ψ 1 = C - D := by
      dsimp [Ψ, G, L, C, D]
      simp
    have hΨ0 : Ψ 0 = 0 := by
      dsimp [Ψ, G, L]
      simp
    rw [h_integral_eq, hΨ1, hΨ0, sub_zero]

  have h_int_H : (∫ t in (0:ℝ)..1, H t) = C * (A - B) - A * (C - D) := by
    dsimp [H]
    rw [intervalIntegral.integral_sub (h_int_F_int.const_mul C) (h_int_G_int.const_mul A)]
    simp [h_int_F, h_int_G, mul_sub]
  have h_calc : C * (A - B) - A * (C - D) = A * D - B * C := by ring
  rw [h_calc] at h_int_H
  linarith