import Mathlib
open Affine EuclideanGeometry

noncomputable section

set_option maxHeartbeats 1000000

theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by
  by_cases h_all_true : ∀ P : EuclideanSpace ℝ (Fin2), color P = true
  · exact ⟨true, h_all_true⟩
  · rw [not_forall] at h_all_true
    obtain ⟨G, hG⟩ := h_all_true
    have hG_color : color G = false := by
      have : color G ≠ true := hG
      have h_or : color G = true ∨ color G = false := by simp
      rcases h_or with (ht | hf)
      · exact absurd ht this
      · exact hf
    by_cases h_all_false : ∀ P : EuclideanSpace ℝ (Fin2), color P = false
    · exact ⟨false, h_all_false⟩
    · rw [not_forall] at h_all_false
      obtain ⟨R, hR⟩ := h_all_false
      have hR_color : color R = true := by
        have : color R ≠ false := hR
        have h_or : color R = true ∨ color R = false := by simp
        rcases h_or with (ht | hf)
        · exact ht
        · exact absurd hf this
      have h_ne : R ≠ G := by
        intro heq
        rw [heq] at hR_color
        rw [hR_color] at hG_color
        exact (by decide : true ≠ false) hG_color
      have h_dist_pos : dist R G >0 := by
        by_contra! hle
        have h_eq : dist R G =0 := by
          have h_nonneg : dist R G ≥0 := dist_nonneg
          linarith
        have heq : R = G := (dist_eq_zero).mp h_eq
        exact h_ne heq
      set d := dist R G with hd_def
      have hd_pos : d >0 := h_dist_pos
      have hd_ne_zero : d ≠0 := by linarith
      sorry