import Mathlib

abbrev putnam_2025_a4_solution : ℕ := 3

open Matrix
open Real

lemma centralizer_commutative_2x2 {A B C : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : A * B = B * A) (hCB : C * B = B * C)
    (hB_not_scalar : ∀ (r : ℝ), B ≠ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    A * C = C * A := by

  have hAB00 : (A * B) 0 0 = (B * A) 0 0 := by rw [hAB]
  have hAB01 : (A * B) 0 1 = (B * A) 0 1 := by rw [hAB]
  have hAB10 : (A * B) 1 0 = (B * A) 1 0 := by rw [hAB]
  have hAB11 : (A * B) 1 1 = (B * A) 1 1 := by rw [hAB]
  simp [Matrix.mul_apply] at hAB00 hAB01 hAB10 hAB11
  have h_eq00 : (A 0 1) * (B 1 0) = (B 0 1) * (A 1 0) := by linarith [hAB00]
  have h_eq11 : (A 1 0) * (B 0 1) = (B 1 0) * (A 0 1) := by linarith [hAB11]
  have h_eq01 : (B 0 1) * (A 0 0 - A 1 1) = (A 0 1) * (B 0 0 - B 1 1) := by linarith [hAB01]
  have h_eq10 : (B 1 0) * (A 1 1 - A 0 0) = (A 1 0) * (B 1 1 - B 0 0) := by linarith [hAB10]

  have hCB00 : (C * B) 0 0 = (B * C) 0 0 := by rw [hCB]
  have hCB01 : (C * B) 0 1 = (B * C) 0 1 := by rw [hCB]
  have hCB10 : (C * B) 1 0 = (B * C) 1 0 := by rw [hCB]
  have hCB11 : (C * B) 1 1 = (B * C) 1 1 := by rw [hCB]
  simp [Matrix.mul_apply] at hCB00 hCB01 hCB10 hCB11
  have h_eq00' : (C 0 1) * (B 1 0) = (B 0 1) * (C 1 0) := by linarith [hCB00]
  have h_eq11' : (C 1 0) * (B 0 1) = (B 1 0) * (C 0 1) := by linarith [hCB11]
  have h_eq01' : (B 0 1) * (C 0 0 - C 1 1) = (C 0 1) * (B 0 0 - B 1 1) := by linarith [hCB01]
  have h_eq10' : (B 1 0) * (C 1 1 - C 0 0) = (C 1 0) * (B 1 1 - B 0 0) := by linarith [hCB10]

  by_cases hb : B 0 1 ≠ 0
  ·
    have hz1 : A 1 0 = ((B 1 0) / (B 0 1)) * (A 0 1) := by
      field_simp [hb]
      linarith [h_eq00]
    have hz2 : C 1 0 = ((B 1 0) / (B 0 1)) * (C 0 1) := by
      field_simp [hb]
      linarith [h_eq00']
    have hw1 : A 1 1 = A 0 0 - (A 0 1) * (B 0 0 - B 1 1) / (B 0 1) := by
      field_simp [hb]
      linarith [h_eq01]
    have hw2 : C 1 1 = C 0 0 - (C 0 1) * (B 0 0 - B 1 1) / (B 0 1) := by
      field_simp [hb]
      linarith [h_eq01']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, hz1, hz2, hw1, hw2]
      <;> ring
  ·
    have hb0 : B 0 1 = 0 := by simpa using hb
    rw [hb0] at h_eq00 h_eq01 h_eq00' h_eq01'
    by_cases hc : B 1 0 ≠ 0
    ·
      have h_eq00_simp : (A 0 1) * (B 1 0) =0 := by
        simpa [hb0] using h_eq00
      have h_eq00'_simp : (C 0 1) * (B 1 0) =0 := by
        simpa [hb0] using h_eq00'
      have hy1 : A 0 1 =0 := by
        rcases mul_eq_zero.mp h_eq00_simp with (h | h)
        · exact h
        · exfalso; exact hc h
      have hy2 : C 0 1 =0 := by
        rcases mul_eq_zero.mp h_eq00'_simp with (h | h)
        · exact h
        · exfalso; exact hc h
      have hw1 : A 1 1 = A 0 0 + (A 1 0) * (B 1 1 - B 0 0) / (B 1 0) := by
        field_simp [hc]
        linarith [h_eq10]
      have hw2 : C 1 1 = C 0 0 + (C 1 0) * (B 1 1 - B 0 0) / (B 1 0) := by
        field_simp [hc]
        linarith [h_eq10']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, hy1, hy2, hw1, hw2]
        <;> ring
    ·
      have hc0 : B 1 0 =0 := by simpa using hc
      rw [hc0] at h_eq00 h_eq10 h_eq00' h_eq10'

      have h_ne : B 0 0 ≠ B 1 1 := by
        intro h_eq
        apply hB_not_scalar (B 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h_eq, hb0, hc0]
      have hy1 : A 0 1 =0 := by
        have htemp : (A 0 1) * (B 0 0 - B 1 1) =0 := by linarith
        rcases mul_eq_zero.mp htemp with (h | h)
        · exact h
        · exfalso; exact h_ne (by linarith)
      have hz1 : A 1 0 =0 := by
        have htemp : (A 1 0) * (B 1 1 - B 0 0) =0 := by linarith
        rcases mul_eq_zero.mp htemp with (h | h)
        · exact h
        · exfalso; exact h_ne (by linarith)
      have hy2 : C 0 1 =0 := by
        have htemp : (C 0 1) * (B 0 0 - B 1 1) =0 := by linarith
        rcases mul_eq_zero.mp htemp with (h | h)
        · exact h
        · exfalso; exact h_ne (by linarith)
      have hz2 : C 1 0 =0 := by
        have htemp : (C 1 0) * (B 1 1 - B 0 0) =0 := by linarith
        rcases mul_eq_zero.mp htemp with (h | h)
        · exact h
        · exfalso; exact h_ne (by linarith)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, hy1, hz1, hy2, hz2]
      <;> ring

theorem putnam_2025_a4 :
  IsLeast {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))}
  putnam_2025_a4_solution :=
by

  have h_rank1_prod (u v w x : Fin 3 → ℝ) : (vecMulVec u v) * (vecMulVec w x) = (dotProduct v w) • vecMulVec u x := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec, dotProduct, Fin.sum_univ_three]
    ring
  constructor
  ·

    set α : ℝ := 2*π*(1012 : ℝ)/2025 with hα
    set β : ℝ := Real.sqrt (-cos α) with hβ
    have hcos_neg : cos α < 0 := by
      rw [hα]
      have h_eq : 2*π*(1012 : ℝ)/2025 = π - π/2025 := by ring
      rw [h_eq]
      rw [cos_pi_sub]
      have hpos : cos (π/2025) >0 := by
        apply cos_pos_of_mem_Ioo
        constructor
        · have h : -(π/2) < 0 := by linarith [Real.pi_pos]
          have h' : 0 < π/2025 := by positivity
          linarith
        · nlinarith [Real.pi_pos]
      linarith
    have hβ_sq : β^2 = -cos α := Real.sq_sqrt (by linarith)
    have hβ_pos : β >0 := by
      apply Real.sqrt_pos.mpr
      linarith
    have hβ_ne_zero : β ≠0 := by linarith

    let u : Fin 2025 → Fin 3 → ℝ := λ k i =>
      let θ := (k.val : ℝ) * α
      match i with
      | 0 => cos θ
      | 1 => sin θ
      | 2 => β
    have hu_nonzero : ∀ k, u k ≠0 := by
      intro k
      intro hzero
      have hzero0 := congr_fun hzero 2
      simp [u] at hzero0
      exact hβ_ne_zero hzero0

    have h_dot : ∀ (i j : Fin 2025), dotProduct (u i) (u j) = cos (((j.val : ℝ) - (i.val : ℝ)) * α) - cos α := by
      intro i j
      have h_cos_sub : cos ((i.val : ℝ) * α) * cos ((j.val : ℝ) * α) + sin ((i.val : ℝ) * α) * sin ((j.val : ℝ) * α) = cos (((j.val : ℝ) - (i.val : ℝ)) * α) := by
        rw [← Real.cos_sub]
        have h1 : ((i.val : ℝ) * α) - ((j.val : ℝ) * α) = ((i.val : ℝ) - (j.val : ℝ)) * α := by ring
        rw [h1]
        have h2 : ((i.val : ℝ) - (j.val : ℝ)) * α = -(((j.val : ℝ) - (i.val : ℝ)) * α) := by ring
        rw [h2]
        rw [Real.cos_neg]
      have hβ_sq' : β * β = -cos α := by
        rw [← sq, hβ_sq]
      simp [u, dotProduct, Fin.sum_univ_three]
      rw [h_cos_sub, hβ_sq']
      ring

    have h_cos_eq_iff (d : ℕ) (hdpos : 1 ≤ d) (hdle : d ≤ 2024) : cos ((d : ℝ) * α) = cos α ↔ d = 1 ∨ d = 2024 := by

      rw [← sub_eq_zero, cos_sub_cos, mul_eq_zero]
      have h2 : (-2 : ℝ) ≠ 0 := by norm_num
      simp [h2, sin_eq_zero_iff]
      constructor
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        ·

          rw [hα] at hk
          have hk' : (k : ℝ) * (2*π) = ((d : ℝ) + 1) * (2*π*1012/2025) := by
            linarith

          have h2π_ne : 2*π ≠ 0 := by positivity
          have hk'' : (k : ℝ) = ((d : ℝ) + 1) * (1012 / 2025) := by
            field_simp [h2π_ne] at hk' ⊢
            linarith

          have hk_int : (k : ℝ) * 2025 = ((d : ℝ) + 1) * 1012 := by
            field_simp at hk'' ⊢
            linarith

          have hk_intz : (k : ℤ) * (2025 : ℤ) = ((d : ℤ) + 1) * (1012 : ℤ) := by
            exact_mod_cast hk_int

          have hdiv : (2025 : ℤ) ∣ ((d : ℤ) + 1) * (1012 : ℤ) := by
            rw [← hk_intz, mul_comm]
            exact dvd_mul_right _ _

          have hgcd : Nat.Coprime 1012 2025 := by norm_num
          have hdiv_nat : (2025 : ℕ) ∣ (d+1)*1012 := by exact_mod_cast hdiv
          have hdiv_nat' : (2025 : ℕ) ∣ 1012*(d+1) := by rw [mul_comm]; exact hdiv_nat
          have hdiv_d : (2025 : ℕ) ∣ (d+1) :=
            hgcd.symm.dvd_of_dvd_mul_left hdiv_nat'

          have h_le : d+1 ≤ 2025 := by omega
          rcases Nat.eq_zero_or_pos (d+1) with (hzero | hpos)
          · omega
          · have h_le' : 2025 ≤ d+1 := Nat.le_of_dvd hpos hdiv_d
            have heq : d+1 = 2025 := by omega
            right; omega
        ·
          rw [hα] at hk
          have hk' : (k : ℝ) * (2*π) = ((d : ℝ) - 1) * (2*π*1012/2025) := by
            linarith
          have h2π_ne : 2*π ≠ 0 := by positivity
          have hk'' : (k : ℝ) = ((d : ℝ) - 1) * (1012 / 2025) := by
            field_simp [h2π_ne] at hk' ⊢
            linarith
          have hk_int : (k : ℝ) * 2025 = ((d : ℝ) - 1) * 1012 := by
            field_simp at hk'' ⊢
            linarith
          have hk_intz : (k : ℤ) * (2025 : ℤ) = ((d : ℤ) - 1) * (1012 : ℤ) := by
            exact_mod_cast hk_int
          have hdiv : (2025 : ℤ) ∣ ((d : ℤ) - 1) * (1012 : ℤ) := by
            rw [← hk_intz, mul_comm]
            exact dvd_mul_right _ _
          have hgcd : Nat.Coprime 1012 2025 := by norm_num
          have hdiv_nat : (2025 : ℕ) ∣ (d-1)*1012 := by exact_mod_cast hdiv
          have hdiv_nat' : (2025 : ℕ) ∣ 1012*(d-1) := by rw [mul_comm]; exact hdiv_nat
          have hdiv_d : (2025 : ℕ) ∣ (d-1) :=
            hgcd.symm.dvd_of_dvd_mul_left hdiv_nat'

          have h_le : d-1 ≤ 2024 := by omega
          rcases Nat.eq_zero_or_pos (d-1) with (hzero | hpos)
          · left; omega
          · have h_le' : 2025 ≤ d-1 := Nat.le_of_dvd hpos hdiv_d
            omega
      · intro h
        rcases h with (h | h)
        · subst h

          right
          refine ⟨(0 : ℤ), ?_⟩
          simp
        · subst h

          left
          refine ⟨(1012 : ℤ), ?_⟩
          rw [hα]
          ring

    let A : Fin 2025 → Matrix (Fin 3) (Fin 3) ℝ := λ i => vecMulVec (u i) (u i)
    refine ⟨A, λ i j hle => ?_⟩
    have hval : i.val ≤ j.val := by
      rw [Fin.le_def] at hle
      exact hle
    by_cases hij : i.val = j.val
    ·
      have heq : i = j := Fin.ext hij
      subst heq
      simp
    ·
      have h_lt : i.val < j.val := Nat.lt_of_le_of_ne hval hij
      set d := j.val - i.val with hd_def
      have hd_pos : 1 ≤ d := by
        dsimp [d]; omega
      have hd_le : d ≤ 2024 := by
        have hj_lt : j.val < 2025 := Fin.is_lt j
        dsimp [d]; omega
      have hd_real : ((j.val : ℝ) - (i.val : ℝ)) = (d : ℝ) := by
        simp [hd_def, Nat.cast_sub hval]
      have h_dot_val : dotProduct (u i) (u j) = cos ((d : ℝ) * α) - cos α := by
        rw [h_dot, hd_real]
      have hprod_eq : A i * A j = (dotProduct (u i) (u j)) • vecMulVec (u i) (u j) :=
        h_rank1_prod (u i) (u i) (u j) (u j)
      have hprod_eq_symm : A j * A i = (dotProduct (u j) (u i)) • vecMulVec (u j) (u i) :=
        h_rank1_prod (u j) (u j) (u i) (u i)
      have h_dot_symm : dotProduct (u i) (u j) = dotProduct (u j) (u i) := dotProduct_comm _ _

      have h_not_parallel (i j : Fin 2025) (hne : i ≠ j) : ¬ ∃ (r : ℝ), u i = r • u j := by
        intro ⟨r, hr⟩
        have hβ_eq : β = r * β := by
          have := congr_fun hr 2
          simpa [u] using this
        have hr1 : r = 1 := by
          field_simp [hβ_ne_zero] at hβ_eq
          linarith

        have hcos_eq : cos ((i.val : ℝ) * α) = cos ((j.val : ℝ) * α) := by
          have := congr_fun hr 0
          simpa [u, hr1] using this
        have hsin_eq : sin ((i.val : ℝ) * α) = sin ((j.val : ℝ) * α) := by
          have := congr_fun hr 1
          simpa [u, hr1] using this

        have hcos_sub_eq_one : cos (((i.val : ℝ) - (j.val : ℝ)) * α) =1 := by
          rw [sub_mul]
          rw [Real.cos_sub, hcos_eq, hsin_eq]
          have := Real.cos_sq_add_sin_sq ((j.val : ℝ) * α)
          nlinarith [this]

        rw [Real.cos_eq_one_iff] at hcos_sub_eq_one
        rcases hcos_sub_eq_one with ⟨n, hn⟩

        rw [hα] at hn

        have h2π_ne : 2*π ≠0 := by positivity
        have hn' : (n : ℝ) = ((i.val : ℝ) - (j.val : ℝ)) * (1012 / 2025) := by
          field_simp [h2π_ne] at hn ⊢
          linarith

        have hn_int : (n : ℝ) * 2025 = ((i.val : ℝ) - (j.val : ℝ)) * 1012 := by
          field_simp at hn' ⊢
          linarith

        have hn_intz : (n : ℤ) * (2025 : ℤ) = ((i.val : ℤ) - (j.val : ℤ)) * (1012 : ℤ) := by
          exact_mod_cast hn_int

        have hdiv : (2025 : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) * (1012 : ℤ) := by
          rw [← hn_intz, mul_comm]
          exact dvd_mul_right _ _
        have hgcd : Nat.Coprime 1012 2025 := by norm_num
        have hgcd_int : IsCoprime (1012 : ℤ) (2025 : ℤ) := by exact_mod_cast hgcd
        have hdiv_diff : (2025 : ℤ) ∣ (i.val : ℤ) - (j.val : ℤ) := by
          have hdiv' : (2025 : ℤ) ∣ (1012 : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) := by
            rw [mul_comm]; exact hdiv
          exact hgcd_int.symm.dvd_of_dvd_mul_left hdiv'

        have hdiff_ne_zero : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
          intro hzero
          apply hne
          apply Fin.ext
          omega

        have hi_val : (i.val : ℤ) ≤ 2024 := by
          have h := Fin.is_lt i
          have h' : i.val ≤ 2024 := by omega
          exact_mod_cast h'
        have hj_val : (j.val : ℤ) ≤ 2024 := by
          have h := Fin.is_lt j
          have h' : j.val ≤ 2024 := by omega
          exact_mod_cast h'
        have h_diff_range_lo : -2024 ≤ (i.val : ℤ) - (j.val : ℤ) := by omega
        have h_diff_range_hi : (i.val : ℤ) - (j.val : ℤ) ≤ 2024 := by omega

        have hdiff_zero : (i.val : ℤ) - (j.val : ℤ) = 0 := by
          rcases hdiv_diff with ⟨q, hq⟩

          by_cases hqpos : q ≥ 1
          · have : 2025 ≤ 2025 * q := by
              nlinarith
            omega
          · by_cases hqneg : q ≤ -1
            · have : 2025 * q ≤ -2025 := by
                nlinarith
              omega
            ·
              have hqzero : q = 0 := by omega
              rw [hq, hqzero, mul_zero]
        apply hdiff_ne_zero
        exact hdiff_zero
      have hij_ne : i ≠ j := by
        intro heq; subst heq; exact lt_irrefl _ h_lt
      have h_comm_iff : A i * A j = A j * A i ↔ dotProduct (u i) (u j) = 0 := by
        constructor
        · intro hcomm
          rw [hprod_eq, hprod_eq_symm] at hcomm
          have h_same_scalar : dotProduct (u i) (u j) = dotProduct (u j) (u i) := dotProduct_comm _ _
          rw [← h_same_scalar] at hcomm
          by_contra! h_dot_ne

          have h_eq_vec : vecMulVec (u i) (u j) = vecMulVec (u j) (u i) := by
            apply (smul_right_inj h_dot_ne).mp
            exact hcomm

          have h_ui_eq_uj : u i = u j := by
            ext k
            have h_entry : (u i) k * β = (u j) k * β := by
              have := congr_fun (congr_fun h_eq_vec k) 2
              simpa [vecMulVec, u] using this
            field_simp [hβ_ne_zero] at h_entry
            exact h_entry
          have h_contra := h_not_parallel i j hij_ne
          apply h_contra
          exact ⟨1, by simpa using h_ui_eq_uj⟩
        · intro h_dot_zero
          have h_dot_zero' : dotProduct (u j) (u i) = 0 := by rwa [dotProduct_comm] at h_dot_zero
          rw [hprod_eq, hprod_eq_symm, h_dot_zero, h_dot_zero', zero_smul, zero_smul]
      rw [h_comm_iff, h_dot_val]
      have h_zero_iff : cos ((d : ℝ) * α) - cos α = 0 ↔ d = 1 ∨ d = 2024 := by
        rw [sub_eq_zero, h_cos_eq_iff d hd_pos hd_le]
      rw [h_zero_iff]

      have hd_ne_zero : d ≠ 0 := by omega
      constructor
      · intro h
        rcases h with (h | h)
        · rw [h]; simp
        · rw [h]; simp
      · intro h
        simp [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with (h0 | h1 | h2024)
        · exfalso; exact hd_ne_zero h0
        · left; exact h1
        · right; exact h2024
  ·
    intro k hk
    rcases hk with ⟨A, hA⟩
    by_contra! hlt
    have hk_lt_3 : k < 3 := by omega

    let i0 : Fin 2025 := ⟨0, by decide⟩
    let i1 : Fin 2025 := ⟨1, by decide⟩
    let i2 : Fin 2025 := ⟨2, by decide⟩
    have h01 : i0 ≤ i1 := by
      dsimp [i0, i1]; rw [Fin.le_def]; norm_num
    have h12 : i1 ≤ i2 := by
      dsimp [i1, i2]; rw [Fin.le_def]; norm_num
    have h02 : i0 ≤ i2 := by
      dsimp [i0, i2]; rw [Fin.le_def]; norm_num
    have hdiff01 : i1.val - i0.val ∈ ({0, 1, 2024} : Set ℕ) := by
      dsimp [i0, i1]; norm_num
    have hdiff12 : i2.val - i1.val ∈ ({0, 1, 2024} : Set ℕ) := by
      dsimp [i1, i2]; norm_num
    have hdiff02 : i2.val - i0.val ∉ ({0, 1, 2024} : Set ℕ) := by
      dsimp [i0, i2]; norm_num
    have hcomm01 : A i0 * A i1 = A i1 * A i0 :=
      ((hA i0 i1 h01).mpr hdiff01)
    have hcomm12 : A i1 * A i2 = A i2 * A i1 :=
      ((hA i1 i2 h12).mpr hdiff12)
    have hnoncomm02 : A i0 * A i2 ≠ A i2 * A i0 := by
      intro h
      apply hdiff02
      exact ((hA i0 i2 h02).mp h)
    interval_cases k
    ·
      have h_eq : A i0 = A i2 := by
        ext i j
        exact i.elim0
      rw [h_eq] at hnoncomm02
      apply hnoncomm02
      rfl
    ·
      have h_comm : A i0 * A i2 = A i2 * A i0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, mul_comm]
      exact hnoncomm02 h_comm
    ·
      by_cases h_scalar : ∃ (r : ℝ), A i1 = r • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      · rcases h_scalar with ⟨r, hr⟩
        let i3 : Fin 2025 := ⟨3, by decide⟩
        have h13 : i1 ≤ i3 := by
          dsimp [i1, i3]; rw [Fin.le_def]; norm_num
        have hdiff13 : i3.val - i1.val ∉ ({0,1, 2024} : Set ℕ) := by
          dsimp [i1, i3]; norm_num
        have h_noncomm13 : A i1 * A i3 ≠ A i3 * A i1 := by
          intro h
          apply hdiff13
          exact ((hA i1 i3 h13).mp h)
        have hcomm13 : A i1 * A i3 = A i3 * A i1 := by
          rw [hr]
          simp
        exact h_noncomm13 hcomm13
      ·
        have h_non_scalar : ∀ (r : ℝ), A i1 ≠ r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          intro r heq
          apply h_scalar
          exact ⟨r, heq⟩
        have hcomm02 : A i0 * A i2 = A i2 * A i0 :=
          centralizer_commutative_2x2 hcomm01 hcomm12.symm h_non_scalar
        exact hnoncomm02 hcomm02