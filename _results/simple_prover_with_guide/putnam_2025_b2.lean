import Mathlib

open Set Real MeasureTheory Interval

theorem putnam_2025_b2
    (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_mono : StrictMonoOn f (Icc 0 1))
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    (∫ x in (0:ℝ)..1, x * f x) / (∫ x in (0:ℝ)..1, f x) <
    (∫ x in (0:ℝ)..1, x * (f x) ^ 2) / (∫ x in (0:ℝ)..1, (f x) ^ 2) := by
  set A := ∫ x in (0:ℝ)..1, f x with hA
  set B := ∫ x in (0:ℝ)..1, (f x) ^ 2 with hB
  set C := ∫ x in (0:ℝ)..1, x * f x with hC
  set D := ∫ x in (0:ℝ)..1, x * (f x) ^ 2 with hD
  have h01 : (0:ℝ) < 1 := by norm_num
  have h0_le_1 : (0:ℝ) ≤ 1 := by norm_num
  have h0_mem : (0:ℝ) ∈ Icc (0:ℝ) 1 := by
    rw [Set.left_mem_Icc]; exact h0_le_1
  have h1_mem : (1:ℝ) ∈ Icc (0:ℝ) 1 := by
    rw [Set.right_mem_Icc]; exact h0_le_1

  have hf1_pos : 0 < f 1 := by
    have hf0_nonneg : 0 ≤ f 0 := hf_nonneg 0 h0_mem
    have h_lt : f 0 < f 1 := (hf_mono.lt_iff_lt h0_mem h1_mem).mpr h01
    linarith

  have hA_pos : 0 < A := by
    apply intervalIntegral.integral_pos h01 hf_cont
    · intro x hx
      have hx_mem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
      exact hf_nonneg x hx_mem
    · exact ⟨1, h1_mem, hf1_pos⟩
  have hB_pos : 0 < B := by
    have h_cont_sq : ContinuousOn (λ x => (f x) ^ 2) (Icc 0 1) := hf_cont.pow 2
    apply intervalIntegral.integral_pos h01 h_cont_sq
    · intro x hx
      have hx_mem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
      have hfx_nonneg : 0 ≤ f x := hf_nonneg x hx_mem
      nlinarith
    · refine ⟨1, h1_mem, ?_⟩
      nlinarith

  have h_lt_equiv : C / A < D / B ↔ C * B < D * A := by
    constructor
    · intro hdiv
      have h_mul_pos : 0 < A * B := mul_pos hA_pos hB_pos
      have h1 : (C / A) * (A * B) < (D / B) * (A * B) := mul_lt_mul_of_pos_right hdiv h_mul_pos
      have h2 : (C / A) * (A * B) = C * B := by field_simp [hA_pos.ne.symm]
      have h3 : (D / B) * (A * B) = D * A := by field_simp [hB_pos.ne.symm]
      rw [h2, h3] at h1; exact h1
    · intro hmul
      have h_mul_pos : 0 < A * B := mul_pos hA_pos hB_pos
      have h1 : (C * B) / (A * B) < (D * A) / (A * B) :=
        (div_lt_div_iff_of_pos_right h_mul_pos).mpr hmul
      have h2 : (C * B) / (A * B) = C / A := by field_simp [hA_pos.ne.symm, hB_pos.ne.symm]
      have h3 : (D * A) / (A * B) = D / B := by field_simp [hA_pos.ne.symm, hB_pos.ne.symm]
      rw [h2, h3] at h1; exact h1
  apply h_lt_equiv.mpr

  have h_int_f : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable_of_Icc h0_le_1
  have h_int_f_sq : IntervalIntegrable (fun y => (f y) ^ 2) volume 0 1 :=
    (hf_cont.pow 2).intervalIntegrable_of_Icc h0_le_1
  have h_int_y_f : IntervalIntegrable (fun y => y * f y) volume 0 1 :=
    ((continuous_id.continuousOn).mul hf_cont).intervalIntegrable_of_Icc h0_le_1
  have h_int_y_f_sq : IntervalIntegrable (fun y => y * (f y) ^ 2) volume 0 1 :=
    ((continuous_id.continuousOn).mul (hf_cont.pow 2)).intervalIntegrable_of_Icc h0_le_1

  have h_inner (x : ℝ) : ∫ y in (0:ℝ)..1, (x-y) * f x * f y * (f x - f y) =
      x * (f x)^2 * A - x * f x * B - (f x)^2 * C + f x * D := by
    have h_expand : (fun y => (x-y) * f x * f y * (f x - f y)) =
        (fun y => x*(f x)^2*f y - x*f x*(f y)^2 - (f x)^2*(y*f y) + f x*(y*(f y)^2)) := by
      ext y; ring
    rw [h_expand]
    set F1 := fun (y : ℝ) => x*(f x)^2*f y - x*f x*(f y)^2 - (f x)^2*(y*f y) + f x*(y*(f y)^2) with hF1
    set F2 := fun (y : ℝ) => (x*(f x)^2*f y - x*f x*(f y)^2) + (-(f x)^2*(y*f y) + f x*(y*(f y)^2)) with hF2
    have h_eq_on : Set.EqOn F1 F2 (Set.uIcc 0 1) := by
      intro y hy; unfold F1 F2; ring
    have h_eq_integral : ∫ y in (0:ℝ)..1, F1 y = ∫ y in (0:ℝ)..1, F2 y :=
      intervalIntegral.integral_congr h_eq_on
    rw [h_eq_integral, hF2]
    have h1 : ∫ y in (0:ℝ)..1, x*(f x)^2*f y = x*(f x)^2 * A := by
      rw [intervalIntegral.integral_const_mul, hA]
    have h2 : ∫ y in (0:ℝ)..1, x*f x*(f y)^2 = x*f x * B := by
      rw [intervalIntegral.integral_const_mul, hB]
    have h3 : ∫ y in (0:ℝ)..1, (f x)^2*(y*f y) = (f x)^2 * C := by
      rw [intervalIntegral.integral_const_mul, hC]
    have h4 : ∫ y in (0:ℝ)..1, f x*(y*(f y)^2) = f x * D := by
      rw [intervalIntegral.integral_const_mul, hD]
    have hi1 : IntervalIntegrable (fun y => x*(f x)^2*f y) volume 0 1 :=
      h_int_f.const_mul (x*(f x)^2)
    have hi2 : IntervalIntegrable (fun y => x*f x*(f y)^2) volume 0 1 :=
      h_int_f_sq.const_mul (x*f x)
    have hi3 : IntervalIntegrable (fun y => (f x)^2*(y*f y)) volume 0 1 :=
      h_int_y_f.const_mul ((f x)^2)
    have hi4 : IntervalIntegrable (fun y => f x*(y*(f y)^2)) volume 0 1 :=
      h_int_y_f_sq.const_mul (f x)
    have hi3' : IntervalIntegrable (fun y => -f x ^ 2 * (y * f y)) volume 0 1 := by
      simpa [neg_mul] using hi3.neg
    have hF : IntervalIntegrable (fun y => x*(f x)^2*f y - x*f x*(f y)^2) volume 0 1 := hi1.sub hi2
    have hG : IntervalIntegrable (fun y => -f x ^ 2 * (y * f y) + f x * (y * (f y)^2)) volume 0 1 :=
      hi3'.add hi4
    rw [intervalIntegral.integral_add hF hG]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_add hi3' hi4]
    rw [h1, h2]
    have h_neg_int : ∫ y in (0:ℝ)..1, -f x ^ 2 * (y * f y) = -∫ y in (0:ℝ)..1, f x ^ 2 * (y * f y) := by
      have : (fun y => -f x ^ 2 * (y * f y)) = (fun y => -(f x ^ 2 * (y * f y))) := by
        ext y; simp [neg_mul]
      rw [this, intervalIntegral.integral_neg]
    rw [h_neg_int, h3, h4]
    ring

  set H := fun x : ℝ => x * (f x)^2 * A - x * f x * B - (f x)^2 * C + f x * D with hH

  have hH_cont : ContinuousOn H (Icc 0 1) := by
    have h_cont_f : ContinuousOn f (Icc 0 1) := hf_cont
    have h_cont_id : ContinuousOn (fun (x : ℝ) => x) (Icc (0:ℝ) 1) := continuous_id.continuousOn
    have h_cont_f_sq : ContinuousOn (fun x => (f x)^2) (Icc 0 1) := hf_cont.pow 2
    have h_cont_x_f_sq : ContinuousOn (fun x => x * (f x)^2) (Icc 0 1) :=
      h_cont_id.mul (s := Icc (0:ℝ) 1) h_cont_f_sq
    have h_cont_x_f : ContinuousOn (fun x => x * f x) (Icc 0 1) :=
      h_cont_id.mul (s := Icc (0:ℝ) 1) h_cont_f
    unfold H
    have h1 : ContinuousOn (fun x => x * (f x)^2 * A) (Icc 0 1) :=
      h_cont_x_f_sq.mul_const A
    have h2 : ContinuousOn (fun x => x * f x * B) (Icc 0 1) :=
      h_cont_x_f.mul_const B
    have h3 : ContinuousOn (fun x => (f x)^2 * C) (Icc 0 1) :=
      h_cont_f_sq.mul_const C
    have h4 : ContinuousOn (fun x => f x * D) (Icc 0 1) :=
      h_cont_f.mul_const D
    have h_left : ContinuousOn (fun x => x * (f x)^2 * A - x * f x * B) (Icc 0 1) :=
      h1.sub h2
    have h_right : ContinuousOn (fun x => (f x)^2 * C - f x * D) (Icc 0 1) :=
      h3.sub h4
    have h_main : ContinuousOn (fun x => (x * (f x)^2 * A - x * f x * B) - ((f x)^2 * C - f x * D)) (Icc 0 1) :=
      h_left.sub h_right
    have h_eq : (fun x => (x * (f x)^2 * A - x * f x * B) - ((f x)^2 * C - f x * D)) =
               (fun x => x * (f x)^2 * A - x * f x * B - (f x)^2 * C + f x * D) := by
      ext x; ring
    rw [h_eq] at h_main
    exact h_main

  have hH_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x := by
    intro x hx
    have hx_eq : H x = ∫ y in (0:ℝ)..1, (x-y) * f x * f y * (f x - f y) := by
      rw [hH]; exact (h_inner x).symm
    rw [hx_eq]
    apply intervalIntegral.integral_nonneg h0_le_1
    intro y hy
    have hfx_nonneg : 0 ≤ f x := hf_nonneg x hx
    have hfy_nonneg : 0 ≤ f y := hf_nonneg y hy
    have h_prod_nonneg : 0 ≤ (x - y) * (f x - f y) := by
      by_cases hxy : x ≤ y
      · have hfxy : f x ≤ f y := (hf_mono.le_iff_le hx hy).mpr hxy
        nlinarith
      · have hyx : y ≤ x := by linarith
        have hfyx : f y ≤ f x := (hf_mono.le_iff_le hy hx).mpr hyx
        nlinarith
    have h_mul_nonneg : 0 ≤ f x * f y := mul_nonneg hfx_nonneg hfy_nonneg
    nlinarith

  have hH_pos_at_1 : 0 < H 1 := by
    have h1_eq : H 1 = ∫ y in (0:ℝ)..1, (1-y) * f 1 * f y * (f 1 - f y) := by
      rw [hH]; exact (h_inner 1).symm
    rw [h1_eq]
    apply intervalIntegral.integral_pos h01
    ·
      have h_cont_int : ContinuousOn (fun y : ℝ => (1-y) * f 1 * f y * (f 1 - f y)) (Icc 0 1) := by
        have h_cont_1_y : ContinuousOn (fun y : ℝ => 1 - y) (Icc 0 1) :=
          (continuous_const.sub continuous_id).continuousOn
        have h_cont_f1 : ContinuousOn (fun _ : ℝ => f 1) (Icc 0 1) := continuousOn_const
        have h_cont_fy : ContinuousOn f (Icc 0 1) := hf_cont
        have h_cont_diff : ContinuousOn (fun y : ℝ => f 1 - f y) (Icc 0 1) :=
          h_cont_f1.sub h_cont_fy

        have h_prod1 : ContinuousOn (fun y : ℝ => (1-y) * f 1) (Icc 0 1) := h_cont_1_y.mul h_cont_f1
        have h_prod2 : ContinuousOn (fun y : ℝ => ((1-y) * f 1) * f y) (Icc 0 1) := h_prod1.mul h_cont_fy
        have h_prod3 : ContinuousOn (fun y : ℝ => (((1-y) * f 1) * f y) * (f 1 - f y)) (Icc 0 1) :=
          h_prod2.mul h_cont_diff
        simpa [mul_assoc] using h_prod3
      exact h_cont_int
    · intro y hy
      have hy_mem : y ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
      have hfx_nonneg : 0 ≤ f 1 := hf_nonneg 1 h1_mem
      have hfy_nonneg : 0 ≤ f y := hf_nonneg y hy_mem
      have h_prod_nonneg : 0 ≤ (1 - y) * (f 1 - f y) := by
        by_cases h1y : 1 ≤ y
        · have hf1y : f 1 ≤ f y := (hf_mono.le_iff_le h1_mem hy_mem).mpr h1y
          nlinarith
        · have hy1 : y ≤ 1 := hy.2
          have hfy1 : f y ≤ f 1 := (hf_mono.le_iff_le hy_mem h1_mem).mpr hy1
          nlinarith
      have h_mul_nonneg : 0 ≤ f 1 * f y := mul_nonneg hfx_nonneg hfy_nonneg
      nlinarith
    ·
      by_cases hf0_pos : 0 < f 0
      · refine ⟨0, h0_mem, ?_⟩
        have : (1-0) * f 1 * f 0 * (f 1 - f 0) = f 1 * f 0 * (f 1 - f 0) := by ring
        rw [this]
        have h_lt : f 0 < f 1 := (hf_mono.lt_iff_lt h0_mem h1_mem).mpr h01
        have h_diff_pos : 0 < f 1 - f 0 := sub_pos.mpr h_lt
        have h_prod_pos : 0 < f 1 * f 0 := mul_pos hf1_pos hf0_pos
        exact mul_pos h_prod_pos h_diff_pos
      · have hf0_nonneg : 0 ≤ f 0 := hf_nonneg 0 h0_mem
        have h_half_mem : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
        refine ⟨1/2, h_half_mem, ?_⟩
        have hpos : 0 < f (1/2) := by
          have : (0:ℝ) < 1/2 := by norm_num
          have hlt : f 0 < f (1/2) := (hf_mono.lt_iff_lt h0_mem h_half_mem).mpr this
          linarith
        have h_lt : f (1/2) < f 1 := by
          have : (1/2 : ℝ) < 1 := by norm_num
          exact (hf_mono.lt_iff_lt h_half_mem h1_mem).mpr this
        have : (1 - 1/2) * f 1 * f (1/2) * (f 1 - f (1/2)) = (1/2) * f 1 * f (1/2) * (f 1 - f (1/2)) := by ring
        rw [this]
        have half_pos : 0 < (1/2 : ℝ) := by norm_num
        have h_diff_pos : 0 < f 1 - f (1/2) := sub_pos.mpr h_lt
        have h_prod1 : 0 < (1/2) * f 1 := mul_pos half_pos hf1_pos
        have h_prod2 : 0 < ((1/2) * f 1) * f (1/2) := mul_pos h_prod1 hpos
        have : (1/2) * f 1 * f (1/2) * (f 1 - f (1/2)) = (((1/2) * f 1) * f (1/2)) * (f 1 - f (1/2)) := by ring
        rw [this]
        exact mul_pos h_prod2 h_diff_pos

  have h_int_H_pos : 0 < ∫ x in (0:ℝ)..1, H x := by
    apply intervalIntegral.integral_pos h01 hH_cont
    · intro x hx
      have hx_mem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
      exact hH_nonneg x hx_mem
    · exact ⟨1, h1_mem, hH_pos_at_1⟩

  have h_int_H_eq : ∫ x in (0:ℝ)..1, H x = 2*(D * A - C * B) := by
    rw [hH]
    have h_int_x_f : IntervalIntegrable (fun x => x * f x) volume 0 1 :=
      ((continuous_id.continuousOn).mul hf_cont).intervalIntegrable_of_Icc h0_le_1
    have h_int_x_f_sq : IntervalIntegrable (fun x => x * (f x) ^ 2) volume 0 1 :=
      ((continuous_id.continuousOn).mul (hf_cont.pow 2)).intervalIntegrable_of_Icc h0_le_1
    have hi1 : IntervalIntegrable (fun x => x*(f x)^2*A) volume 0 1 := h_int_x_f_sq.mul_const A
    have hi2 : IntervalIntegrable (fun x => x*f x*B) volume 0 1 := h_int_x_f.mul_const B
    have hi3 : IntervalIntegrable (fun x => (f x)^2*C) volume 0 1 := h_int_f_sq.mul_const C
    have hi4 : IntervalIntegrable (fun x => f x*D) volume 0 1 := h_int_f.mul_const D
    have hi3' : IntervalIntegrable (fun x => - (f x)^2 * C) volume 0 1 := by
      simpa [neg_mul] using hi3.neg
    have hF : IntervalIntegrable (fun x => x*(f x)^2*A - x*f x*B) volume 0 1 := hi1.sub hi2
    have hG : IntervalIntegrable (fun x => - (f x)^2*C + f x*D) volume 0 1 := hi3'.add hi4
    have h_eq : (fun x => x*(f x)^2*A - x*f x*B - (f x)^2*C + f x*D) =
        (fun x => (x*(f x)^2*A - x*f x*B) + (-(f x)^2*C + f x*D)) := by
      ext x; ring
    rw [h_eq]
    rw [intervalIntegral.integral_add hF hG]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_add hi3' hi4]
    simp [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg]
    rw [← hD, ← hC, ← hB, ← hA]
    ring

  rw [h_int_H_eq] at h_int_H_pos
  have h2pos : 0 < (2:ℝ) := by norm_num
  have hpos : 0 < D*A - C*B := (mul_pos_iff_of_pos_left h2pos).mp h_int_H_pos
  exact sub_pos.mp hpos