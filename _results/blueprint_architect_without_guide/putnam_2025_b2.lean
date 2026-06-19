import Mathlib
import Architect

set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option relaxedAutoImplicit false
set_option autoImplicit false

set_option pp.fullNames true
set_option pp.structureInstances true
set_option pp.coercions.types true
set_option pp.funBinderTypes true
set_option pp.letVarTypes true
set_option pp.piBinderTypes true
set_option pp.numericTypes true
set_option pp.mvars.withType true
set_option pp.deepTerms true
set_option pp.maxSteps 10000

set_option maxHeartbeats 400000

open Set Real MeasureTheory Interval

@[blueprint (statement :=                                                                                                     )]
lemma nonneg_integrand (f : ℝ → ℝ) (hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hf_mono : StrictMonoOn f (Icc (0:ℝ) 1)) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ (x - y) * (f x - f y) * f x * f y := by
  have hfx : 0 ≤ f x := hf_nonneg x hx
  have hfy : 0 ≤ f y := hf_nonneg y hy
  have h_diff : 0 ≤ (x - y) * (f x - f y) := by
    by_cases hxy : x ≤ y
    · have hfxy : f x ≤ f y := hf_mono.monotoneOn hx hy hxy
      nlinarith
    · have hyx : y ≤ x := by linarith
      have hfyx : f y ≤ f x := hf_mono.monotoneOn hy hx hyx
      nlinarith
  have h_prod : 0 ≤ ((x - y) * (f x - f y)) * (f x * f y) := mul_nonneg h_diff (mul_nonneg hfx hfy)
  calc
    0 ≤ ((x - y) * (f x - f y)) * (f x * f y) := h_prod
    _ = ((x - y) * (f x - f y)) * f x * f y := by ring
    _ = (x - y) * (f x - f y) * f x * f y := by ring

@[blueprint (statement :=                                                          )]
lemma pos_integral_f (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc (0:ℝ) 1)) (hf_mono : StrictMonoOn f (Icc (0:ℝ) 1)) (hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) : 0 < ∫ x in (0:ℝ)..1, f x := by
  have hlt : ∃ c ∈ Icc (0:ℝ) 1, 0 < f c := by
    have h01 : f 0 < f 1 := hf_mono (by simp) (by simp) (by norm_num)
    have h0_nonneg : 0 ≤ f 0 := hf_nonneg 0 (by simp)
    by_cases h0pos : 0 < f 0
    · exact ⟨0, by simp, h0pos⟩
    · have h0_eq : f 0 = 0 := by linarith
      have h1pos : 0 < f 1 := by linarith
      exact ⟨1, by simp, h1pos⟩
  refine intervalIntegral.integral_pos (by norm_num) hf_cont (fun x hx => hf_nonneg x (Set.Ioc_subset_Icc_self hx)) hlt

@[blueprint (statement :=                                                             )]
lemma pos_integral_f_sq (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc (0:ℝ) 1)) (hf_mono : StrictMonoOn f (Icc (0:ℝ) 1)) (hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) : 0 < ∫ x in (0:ℝ)..1, (f x)^2 := by
  have hlt_sq : ∃ c ∈ Icc (0:ℝ) 1, 0 < (f c)^2 := by
    have h01 : f 0 < f 1 := hf_mono (by simp) (by simp) (by norm_num)
    have h0_nonneg : 0 ≤ f 0 := hf_nonneg 0 (by simp)
    by_cases h0pos : 0 < f 0
    · exact ⟨0, by simp, by nlinarith⟩
    · have h0_eq : f 0 = 0 := by linarith
      have h1pos : 0 < f 1 := by linarith
      exact ⟨1, by simp, by nlinarith⟩
  have h_cont_sq : ContinuousOn (fun x => (f x)^2) (Icc (0:ℝ) 1) :=
    hf_cont.pow 2
  refine intervalIntegral.integral_pos (by norm_num) h_cont_sq (fun x hx => by
    have : 0 ≤ f x := hf_nonneg x (Set.Ioc_subset_Icc_self hx)
    nlinarith) hlt_sq

@[blueprint (statement :=                                                                                                                                      )]
lemma exists_point_where_integrand_pos (f : ℝ → ℝ) (hf_mono : StrictMonoOn f (Icc (0:ℝ) 1)) (hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) : ∃ (x y : ℝ), x ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo (0:ℝ) 1 ∧ x < y ∧ 0 < (x-y)*(f x - f y)*f x*f y := by
  have hpos : ∀ a : ℝ, 0 < a → a < 1 → 0 < f a := by
    intro a ha ha1
    have haIcc : a ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have h0 : f 0 < f a := hf_mono (by simp) haIcc (by exact ha)
    have h0_nonneg : 0 ≤ f 0 := hf_nonneg 0 (by simp)
    linarith
  set x := (1/3 : ℝ) with hx_def
  set y := (2/3 : ℝ) with hy_def
  have hxIoo : x ∈ Ioo (0:ℝ) 1 := by norm_num
  have hyIoo : y ∈ Ioo (0:ℝ) 1 := by norm_num
  have hxy : x < y := by norm_num
  have hfx : 0 < f x := hpos x (by norm_num) (by norm_num)
  have hfy : 0 < f y := hpos y (by norm_num) (by norm_num)
  have h_diff : (x-y)*(f x - f y) > 0 := by
    have hfxy : f x < f y := hf_mono (⟨by norm_num, by norm_num⟩) (⟨by norm_num, by norm_num⟩) (by norm_num)
    nlinarith
  have h_prod : 0 < (x-y)*(f x - f y)*f x*f y := by
    have h_mul : (x-y)*(f x - f y)*f x*f y = ((x-y)*(f x - f y)) * (f x * f y) := by ring
    rw [h_mul]
    exact mul_pos h_diff (mul_pos hfx hfy)
  exact ⟨x, y, hxIoo, hyIoo, hxy, h_prod⟩

@[blueprint
  (statement :=                                                                                         )
  (proof :=                                                                                                                                                                                                                                                                                                                                                                                          )]
lemma double_integral_pos (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc (0:ℝ) 1)) (hf_mono : StrictMonoOn f (Icc (0:ℝ) 1)) (hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) : 0 < ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (x-y)*(f x - f y)*f x*f y := by
  set g : ℝ → ℝ → ℝ := fun x y => (x-y)*(f x - f y)*f x*f y with hg
  have hg_nonneg : ∀ x y, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → 0 ≤ g x y :=
    nonneg_integrand f hf_nonneg hf_mono
  set s := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1) with hs
  have hg_cont : ContinuousOn (Function.uncurry g) s := by
    have hfst : ContinuousOn (fun (p : ℝ × ℝ) => f p.1) s :=
      hf_cont.comp (continuousOn_fst (s := s)) (by
        intro p hp
        exact hp.1)
    have hsnd : ContinuousOn (fun (p : ℝ × ℝ) => f p.2) s :=
      hf_cont.comp (continuousOn_snd (s := s)) (by
        intro p hp
        exact hp.2)
    have hx : ContinuousOn (fun (p : ℝ × ℝ) => p.1) s := continuousOn_fst
    have hy : ContinuousOn (fun (p : ℝ × ℝ) => p.2) s := continuousOn_snd
    have hsub1 : ContinuousOn (fun (p : ℝ × ℝ) => p.1 - p.2) s :=
      ContinuousOn.sub hx hy
    have hsub2 : ContinuousOn (fun (p : ℝ × ℝ) => f p.1 - f p.2) s :=
      ContinuousOn.sub hfst hsnd
    have hAB : ContinuousOn (fun (p : ℝ × ℝ) => (p.1 - p.2) * (f p.1 - f p.2)) s :=
      ContinuousOn.mul hsub1 hsub2
    have hABC : ContinuousOn (fun (p : ℝ × ℝ) => ((p.1 - p.2) * (f p.1 - f p.2)) * f p.1) s :=
      ContinuousOn.mul hAB hfst
    have hABCD : ContinuousOn (fun (p : ℝ × ℝ) => (((p.1 - p.2) * (f p.1 - f p.2)) * f p.1) * f p.2) s :=
      ContinuousOn.mul hABC hsnd
    simpa [g, Function.uncurry] using hABCD

  have h_bound_exists : ∃ M : ℝ, ∀ p : ℝ × ℝ, p ∈ s → |g p.1 p.2| ≤ M := by
    have h_compact : IsCompact s := isCompact_Icc.prod isCompact_Icc
    have h_cont : ContinuousOn (fun (p : ℝ × ℝ) => g p.1 p.2) s := hg_cont
    rcases h_compact.exists_bound_of_continuousOn h_cont with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro p hp
    simpa using hM p hp
  rcases h_bound_exists with ⟨M, hM⟩
  set F : ℝ → ℝ := fun x => ∫ y in (0:ℝ)..1, g x y with hF
  have hF_cont : ContinuousOn F (Icc (0:ℝ) 1) := by
    let μ := volume.restrict (Ioc (0:ℝ) 1)
    have h_meas : ∀ x ∈ Icc (0:ℝ) 1, AEStronglyMeasurable (fun y => g x y) μ := by
      intro x hx
      have h_cont_gx : ContinuousOn (fun y => g x y) (Ioc (0:ℝ) 1) :=
        hg_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) (by
          intro y hy
          rw [hs]
          exact Set.mem_prod.mpr ⟨hx, mem_Icc_of_Ioc hy⟩)
      exact h_cont_gx.aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ x, x ∈ Icc (0:ℝ) 1 → ∀ᵐ a ∂μ, ‖(fun y => g x y) a‖ ≤ M := by
      intro x hx
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro a ha
      have ha_Icc : a ∈ Icc (0:ℝ) 1 := mem_Icc_of_Ioc ha
      have hmem : (x, a) ∈ s := by
        rw [hs]
        exact Set.mem_prod.mpr ⟨hx, ha_Icc⟩
      have h_abs : |g x a| ≤ M := hM (x, a) hmem
      simpa [Real.norm_eq_abs] using h_abs
    have bound_integrable : Integrable (fun _ : ℝ => M) μ := by
      have hmeas : volume (Ioc (0:ℝ) 1) ≠ ⊤ :=
        (measure_Ioc_lt_top (μ := volume) (a := (0:ℝ)) (b := 1)).ne
      have hC : ‖M‖ₑ ≠ ⊤ := by simp
      have h := integrableOn_const hmeas hC
      simpa [μ] using h
    have h_cont_global : ∀ᵐ a ∂μ, ContinuousOn (fun (x : ℝ) => g x a) (Icc (0:ℝ) 1) := by
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro a ha
      have h_cont_gxa : ContinuousOn (fun x => g x a) (Icc (0:ℝ) 1) :=
        hg_cont.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const) (by
          intro x hx
          rw [hs]
          exact Set.mem_prod.mpr ⟨hx, mem_Icc_of_Ioc ha⟩)
      exact h_cont_gxa
    have h := continuousOn_of_dominated h_meas h_bound bound_integrable h_cont_global
    simpa [F, μ, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using h

  rcases exists_point_where_integrand_pos f hf_mono hf_nonneg with ⟨x0, y0, hx0, hy0, hx0_lt_y0, hpos⟩
  have hx0_Icc : x0 ∈ Icc (0:ℝ) 1 := by
    rcases hx0 with ⟨hx0_left, hx0_right⟩
    exact ⟨hx0_left.le, hx0_right.le⟩
  have hy0_Icc : y0 ∈ Icc (0:ℝ) 1 := by
    rcases hy0 with ⟨hy0_left, hy0_right⟩
    exact ⟨hy0_left.le, hy0_right.le⟩
  have hpos_inner : 0 < F x0 := by
    rw [hF]

    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
    ·
      exact hg_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) (by
        intro y hy
        rw [hs]
        exact Set.mem_prod.mpr ⟨hx0_Icc, hy⟩)
    ·
      intro y hy
      apply hg_nonneg x0 y hx0_Icc
      exact mem_Icc_of_Ioc hy
    ·
      refine ⟨y0, hy0_Icc, ?_⟩
      rw [hg]
      exact hpos

  refine intervalIntegral.integral_pos (by norm_num) hF_cont ?_ ?_
  ·
    intro x hx
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro y hy
    apply hg_nonneg x y (mem_Icc_of_Ioc hx) hy
  ·
    refine ⟨x0, hx0_Icc, hpos_inner⟩

@[blueprint
  (statement :=                                                                                                )
  (proof :=                                                                                                                                                                                                                                                  )]
lemma diff_eq_half_double_integral (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc (0:ℝ) 1)) (hf_mono : StrictMonoOn f (Icc (0:ℝ) 1)) (hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) : (∫ x in (0:ℝ)..1, x * (f x)^2) * (∫ x in (0:ℝ)..1, f x) - (∫ x in (0:ℝ)..1, x * f x) * (∫ x in (0:ℝ)..1, (f x)^2) = (1/2 : ℝ) * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (x-y)*(f x - f y)*f x*f y) := by
  have h0 : (0:ℝ) ≤ 1 := by norm_num
  set F1 := fun x : ℝ => x*(f x)^2
  set F2 := fun y : ℝ => f y
  set G1 := fun x : ℝ => x*f x
  set G2 := fun y : ℝ => (f y)^2
  set H := fun (x y : ℝ) => F1 x * F2 y - G1 x * G2 y

  have h_int_prod_of_cont (φ : ℝ → ℝ → ℝ) (h_cont : ContinuousOn (Function.uncurry φ) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) :
    Integrable (Function.uncurry φ) ((volume.restrict (Ι (0:ℝ) 1)).prod (volume.restrict (Ι (0:ℝ) 1))) := by
    have h_compact : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have h_int_compact : IntegrableOn (Function.uncurry φ) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
      ContinuousOn.integrableOn_compact h_compact h_cont
    rw [Measure.prod_restrict, ← IntegrableOn]
    have hIoc : Ι (0:ℝ) 1 = Ioc (0:ℝ) 1 := Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)
    rw [hIoc]
    apply h_int_compact.mono_set
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

  have h_cont_fst : ContinuousOn (fun (p : ℝ × ℝ) => f p.1) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    hf_cont.comp (continuous_fst.continuousOn) (by intro p hp; exact hp.1)
  have h_cont_snd : ContinuousOn (fun (p : ℝ × ℝ) => f p.2) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    hf_cont.comp (continuous_snd.continuousOn) (by intro p hp; exact hp.2)
  have h_cont_fst_id : ContinuousOn (fun (p : ℝ × ℝ) => p.1) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    continuous_fst.continuousOn
  have h_cont_snd_id : ContinuousOn (fun (p : ℝ × ℝ) => p.2) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    continuous_snd.continuousOn

  have h_cont_F1F2 : ContinuousOn (Function.uncurry (fun (x y : ℝ) => F1 x * F2 y)) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    have h_sq1 : ContinuousOn (fun (p : ℝ × ℝ) => (f p.1)^2) _ := h_cont_fst.pow 2
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.1*(f p.1)^2) _ := h_cont_fst_id.mul h_sq1
    exact h1.mul h_cont_snd
  have h_cont_G1G2 : ContinuousOn (Function.uncurry (fun (x y : ℝ) => G1 x * G2 y)) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.1*f p.1) _ := h_cont_fst_id.mul h_cont_fst
    have h2 : ContinuousOn (fun p : ℝ × ℝ => (f p.2)^2) _ := h_cont_snd.pow 2
    exact h1.mul h2
  have h_cont_H : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    have h_sq1 : ContinuousOn (fun (p : ℝ × ℝ) => (f p.1)^2) _ := h_cont_fst.pow 2
    have h_sq2 : ContinuousOn (fun (p : ℝ × ℝ) => (f p.2)^2) _ := h_cont_snd.pow 2
    have hA : ContinuousOn (fun p : ℝ × ℝ => p.1*(f p.1)^2 * f p.2) _ :=
      ((h_cont_fst_id.mul h_sq1).mul h_cont_snd)
    have hB : ContinuousOn (fun p : ℝ × ℝ => p.1*f p.1 * (f p.2)^2) _ :=
      ((h_cont_fst_id.mul h_cont_fst).mul h_sq2)
    exact hA.sub hB

  have h_int_F1F2 : Integrable (Function.uncurry (fun (x y : ℝ) => F1 x * F2 y)) ((volume.restrict (Ι (0:ℝ) 1)).prod (volume.restrict (Ι (0:ℝ) 1))) :=
    h_int_prod_of_cont (fun x y => F1 x * F2 y) h_cont_F1F2
  have h_int_G1G2 : Integrable (Function.uncurry (fun (x y : ℝ) => G1 x * G2 y)) ((volume.restrict (Ι (0:ℝ) 1)).prod (volume.restrict (Ι (0:ℝ) 1))) :=
    h_int_prod_of_cont (fun x y => G1 x * G2 y) h_cont_G1G2
  have h_int_H : Integrable (Function.uncurry H) ((volume.restrict (Ι (0:ℝ) 1)).prod (volume.restrict (Ι (0:ℝ) 1))) :=
    h_int_prod_of_cont H h_cont_H
  have h_int_H_swap : Integrable (Function.uncurry (fun (x y : ℝ) => H y x)) ((volume.restrict (Ι (0:ℝ) 1)).prod (volume.restrict (Ι (0:ℝ) 1))) := by
    simpa using h_int_H.swap

  have h_prod1 : (∫ x in (0:ℝ)..1, F1 x) * (∫ y in (0:ℝ)..1, F2 y) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (F1 x * F2 y) := by
    calc
      (∫ x in (0:ℝ)..1, F1 x) * (∫ y in (0:ℝ)..1, F2 y) = (∫ x in (0:ℝ)..1, F1 x * (∫ y in (0:ℝ)..1, F2 y)) := by
        rw [← intervalIntegral.integral_mul_const]
      _ = ∫ x in (0:ℝ)..1, (∫ y in (0:ℝ)..1, F1 x * F2 y) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [← intervalIntegral.integral_const_mul (r := F1 x) (f := F2)]
  have h_prod2 : (∫ x in (0:ℝ)..1, G1 x) * (∫ y in (0:ℝ)..1, G2 y) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (G1 x * G2 y) := by
    calc
      (∫ x in (0:ℝ)..1, G1 x) * (∫ y in (0:ℝ)..1, G2 y) = (∫ x in (0:ℝ)..1, G1 x * (∫ y in (0:ℝ)..1, G2 y)) := by
        rw [← intervalIntegral.integral_mul_const]
      _ = ∫ x in (0:ℝ)..1, (∫ y in (0:ℝ)..1, G1 x * G2 y) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [← intervalIntegral.integral_const_mul (r := G1 x) (f := G2)]

  have h_convert (φ : ℝ → ℝ → ℝ) : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, φ x y) = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, φ x y) := by
    calc
      (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, φ x y) = (∫ x in (0:ℝ)..1, ∫ y, φ x y ∂(volume.restrict (Ι (0:ℝ) 1))) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [intervalIntegral.integral_of_le h0, Set.uIoc_of_le h0]
      _ = (∫ x, ∫ y, φ x y ∂(volume.restrict (Ι (0:ℝ) 1)) ∂(volume.restrict (Ι (0:ℝ) 1))) := by
        rw [intervalIntegral.integral_of_le h0, Set.uIoc_of_le h0]
      _ = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, φ x y) := rfl
  have h_convert_back (φ : ℝ → ℝ → ℝ) : (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, φ x y) = (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, φ x y) := by
    calc
      (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, φ x y) = (∫ x, ∫ y, φ x y ∂(volume.restrict (Ι (0:ℝ) 1)) ∂(volume.restrict (Ι (0:ℝ) 1))) := rfl
      _ = (∫ x in (0:ℝ)..1, ∫ y, φ x y ∂(volume.restrict (Ι (0:ℝ) 1))) := by
        rw [intervalIntegral.integral_of_le h0, Set.uIoc_of_le h0]
      _ = (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, φ x y) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [intervalIntegral.integral_of_le h0, Set.uIoc_of_le h0]

  have h_LHS_double : (∫ x in (0:ℝ)..1, F1 x) * (∫ y in (0:ℝ)..1, F2 y) - (∫ x in (0:ℝ)..1, G1 x) * (∫ y in (0:ℝ)..1, G2 y) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, H x y := by
    rw [h_prod1, h_prod2]

    rw [h_convert (fun x y => F1 x * F2 y), h_convert (fun x y => G1 x * G2 y), h_convert H]

    simpa [H] using (integral_integral_sub h_int_F1F2 h_int_G1G2).symm

  have h_swap_double : (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y) = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H y x) := by
    have h_swap := integral_integral_swap h_int_H
    have h_def : (∫ (y : ℝ) (x : ℝ) in Ι (0:ℝ) 1, H x y) = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H y x) := by rfl
    exact h_swap.trans h_def

  have h_sum : (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y) + (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H y x) = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y + H y x) := by
    simpa using (integral_integral_add h_int_H h_int_H_swap).symm
  have h_double_sum : 2 * (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y) = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y + H y x) := by
    linarith [h_sum, h_swap_double]

  have h_alg_eq : ∀ x y, H x y + H y x = (x-y)*(f x - f y)*f x*f y := by
    intro x y
    dsimp [H, F1, F2, G1, G2]
    ring
  have h_integral_alg : (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y + H y x) = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, (x-y)*(f x - f y)*f x*f y) := by
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    exact h_alg_eq x y

  have h_eq : (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y) = (1/2 : ℝ) * (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, (x-y)*(f x - f y)*f x*f y) := by
    linarith

  calc
    (∫ x in (0:ℝ)..1, F1 x) * (∫ y in (0:ℝ)..1, F2 y) - (∫ x in (0:ℝ)..1, G1 x) * (∫ y in (0:ℝ)..1, G2 y) = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, H x y := h_LHS_double
    _ = (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, H x y) := by rw [h_convert H]
    _ = (1/2 : ℝ) * (∫ (x : ℝ) (y : ℝ) in Ι (0:ℝ) 1, (x-y)*(f x - f y)*f x*f y) := by rw [h_eq]
    _ = (1/2 : ℝ) * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (x-y)*(f x - f y)*f x*f y) := by rw [h_convert_back (fun x y => (x-y)*(f x - f y)*f x*f y)]

@[blueprint (statement :=                                                                                    )]
lemma diff_pos (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc (0:ℝ) 1)) (hf_mono : StrictMonoOn f (Icc (0:ℝ) 1)) (hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) : 0 < (∫ x in (0:ℝ)..1, x * (f x)^2) * (∫ x in (0:ℝ)..1, f x) - (∫ x in (0:ℝ)..1, x * f x) * (∫ x in (0:ℝ)..1, (f x)^2) := by
  rw [diff_eq_half_double_integral f hf_cont hf_mono hf_nonneg]
  have hpos_double : 0 < ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (x-y)*(f x - f y)*f x*f y :=
    double_integral_pos f hf_cont hf_mono hf_nonneg
  nlinarith

@[blueprint (statement :=                                                                                                                                                                                                                                                                                                                                   )]
theorem putnam_2025_b2
    (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_mono : StrictMonoOn f (Icc 0 1))
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    (∫ x in (0:ℝ)..1, x * f x) / (∫ x in (0:ℝ)..1, f x) <
    (∫ x in (0:ℝ)..1, x * (f x) ^ 2) / (∫ x in (0:ℝ)..1, (f x) ^ 2) := by
  have hpos_f : 0 < ∫ x in (0:ℝ)..1, f x := pos_integral_f f hf_cont hf_mono hf_nonneg
  have hpos_fsq : 0 < ∫ x in (0:ℝ)..1, (f x)^2 := pos_integral_f_sq f hf_cont hf_mono hf_nonneg
  have h_diff_pos : 0 < (∫ x in (0:ℝ)..1, x * (f x)^2) * (∫ x in (0:ℝ)..1, f x) - (∫ x in (0:ℝ)..1, x * f x) * (∫ x in (0:ℝ)..1, (f x)^2) :=
    diff_pos f hf_cont hf_mono hf_nonneg
  apply (div_lt_div_iff₀ hpos_f hpos_fsq).mpr
  linarith
