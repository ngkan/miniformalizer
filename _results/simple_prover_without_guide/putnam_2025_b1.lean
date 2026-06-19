import Mathlib

open Affine EuclideanGeometry

theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by

  have lemma_at_most_two (b : Bool) {c : EuclideanSpace ℝ (Fin 2)} (r : ℝ) (hc : color c = b) :
      ¬∃ (x y z : EuclideanSpace ℝ (Fin 2)) (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
        (h_ne_xy : x ≠ y) (h_ne_xz : x ≠ z) (h_ne_yz : y ≠ z)
        (hcolx : color x ≠ b) (hcoly : color y ≠ b) (hcolz : color z ≠ b)
        (hind : AffineIndependent ℝ ![x, y, z]), True := by
    intro h_ex
    rcases h_ex with ⟨x, y, z, hx, hy, hz, h_ne_xy, h_ne_xz, h_ne_yz, hcolx, hcoly, hcolz, hind, _⟩
    let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
      Affine.Simplex.mk ![x, y, z] hind
    have h_eq_center : c = s.circumcenter := by
      apply Affine.Simplex.eq_circumcenter_of_dist_eq s (r := r)
      ·
        have h_span_eq_top : affineSpan ℝ (Set.range ![x, y, z]) = ⊤ := by
          have h_card : Fintype.card (Fin 3) = 2 + 1 := by
            decide
          have h_finrank_vec : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ![x, y, z])) = 2 := by
            have := AffineIndependent.finrank_vectorSpan hind h_card
            simpa using this
          have h_finrank_total : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
            simpa using finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 2)
          have h_vecspan_eq_top : vectorSpan ℝ (Set.range ![x, y, z]) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [h_finrank_total]
            exact h_finrank_vec
          have h_nonempty : (Set.range ![x, y, z]).Nonempty := ⟨x, by simp⟩
          apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ
            (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) h_nonempty).mpr
          exact h_vecspan_eq_top
        have h_range : Set.range s.points = Set.range ![x, y, z] := by
          simp [s]
        have h' : affineSpan ℝ (Set.range s.points) = ⊤ := by
          rw [h_range]
          exact h_span_eq_top
        rw [h']
        exact AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin 2)) _
      · intro i
        fin_cases i <;> simp [s, hx, hy, hz]
    have hx_eq : color x = !b :=
      (by decide : ∀ (x b : Bool), x ≠ b → x = !b) _ _ hcolx
    have hy_eq : color y = !b :=
      (by decide : ∀ (x b : Bool), x ≠ b → x = !b) _ _ hcoly
    have hz_eq : color z = !b :=
      (by decide : ∀ (x b : Bool), x ≠ b → x = !b) _ _ hcolz
    have h_colors_eq : ∀ i j : Fin 3, color (s.points i) = color (s.points j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [s, hx_eq, hy_eq, hz_eq]
    have h_center_color : color s.circumcenter = color (s.points 0) := h s h_colors_eq
    rw [← h_eq_center] at h_center_color
    simp [s, hx_eq] at h_center_color
    have h_neq : ∀ b : Bool, b ≠ !b := by decide
    have h_eq : b = !b := by
      calc
        b = color c := hc.symm
        _ = !b := h_center_color
    exact h_neq b h_eq

  by_cases h_const : ∀ P Q : EuclideanSpace ℝ (Fin 2), color P = color Q
  · refine ⟨color (0 : EuclideanSpace ℝ (Fin 2)), λ P => h_const P _⟩
  · rcases (not_forall.mp h_const) with ⟨A, hA⟩
    rcases (not_forall.mp hA) with ⟨B, hAB⟩

    by_cases hAfalse : color A = false
    · have hBtrue : color B = true := by
        by_cases hB' : color B = true
        · exact hB'
        · exfalso
          apply hAB
          have hBfalse : color B = false := Bool.eq_false_of_not_eq_true hB'
          rw [hAfalse, hBfalse]

      set r := dist A B with hr_def
      have hr_pos : r > 0 := by
        apply dist_pos.mpr
        intro h_eq
        apply hAB
        rw [h_eq]

      sorry
    ·
      sorry