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

open Set
open Matrix
open Fin

@[blueprint (statement :=                                     )]
abbrev putnam_2025_a4_solution : ℕ := 3

@[blueprint (statement :=                                                                                            )]
def S : Set ℕ := {k | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
  ∀ i j : Fin 2025, i ≤ j → (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))}

@[blueprint (statement :=                                                                                                                                                  )]
lemma vecMulVec_comm_iff (u v : Fin 3 → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Matrix.vecMulVec u u * Matrix.vecMulVec v v = Matrix.vecMulVec v v * Matrix.vecMulVec u u ↔
    (dotProduct u v = 0) ∨ (∃ c : ℝ, v = c • u) :=
by
  have hprod1 : Matrix.vecMulVec u u * Matrix.vecMulVec v v = Matrix.vecMulVec u ((dotProduct u v) • v) := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
  have hprod2 : Matrix.vecMulVec v v * Matrix.vecMulVec u u = Matrix.vecMulVec v ((dotProduct u v) • u) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm]
  rw [hprod1, hprod2]
  by_cases hd0 : dotProduct u v = 0
  · rw [hd0]
    simp
  · constructor
    · intro h_eq
      right
      have h_entry (i j : Fin 3) : u i * v j = v i * u j := by
        have h_eq_entry := congr_fun (congr_fun h_eq i) j
        simp [Matrix.vecMulVec_apply, smul_eq_mul] at h_eq_entry
        have htemp : (dotProduct u v) * (u i * v j) = (dotProduct u v) * (v i * u j) := by
          calc
            (dotProduct u v) * (u i * v j) = u i * ((dotProduct u v) * v j) := by ring
            _ = v i * ((dotProduct u v) * u j) := h_eq_entry
            _ = (dotProduct u v) * (v i * u j) := by ring
        exact mul_left_cancel₀ hd0 htemp
      have h_exists_i0 : ∃ i, u i ≠ 0 := by
        contrapose! hu
        ext i; exact hu i
      rcases h_exists_i0 with ⟨i0, hi0⟩
      set c := (u i0)⁻¹ * v i0 with hc_def
      have hc : v = c • u := by
        ext j
        calc
          v j = (u i0)⁻¹ * (u i0 * v j) := by field_simp [hi0]
          _ = (u i0)⁻¹ * (v i0 * u j) := by rw [h_entry i0 j]
          _ = ((u i0)⁻¹ * v i0) * u j := by ring
          _ = c * u j := rfl
          _ = (c • u) j := rfl
      exact ⟨c, hc⟩
    · intro h_or
      rcases h_or with (hd0' | ⟨c, hc⟩)
      · exact absurd hd0' hd0
      · rw [hc]
        simp [Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul]

@[blueprint (statement :=                                                                                                                                                                                                                              )]
lemma exists_vectors : ∃ u : Fin 2025 → (Fin 3 → ℝ),
  (∀ i, u i ≠ 0) ∧
  (∀ i j, i < j → (dotProduct (u i) (u j) = 0 ↔ (j.val - i.val = 1 ∨ j.val - i.val = 2024))) ∧
  (∀ i j, i ≠ j → ¬ ∃ c : ℝ, u j = c • u i) := by

  let α : ℝ := 2 * Real.pi * (1012 : ℝ) / (2025 : ℝ)
  have hcos_neg : Real.cos α < 0 := by
    have hα_eq : α = Real.pi - Real.pi / 2025 := by
      dsimp [α]
      ring
    rw [hα_eq]
    rw [Real.cos_pi_sub]
    have hpos : 0 < Real.cos (Real.pi / 2025) := by
      have hmem : Real.pi / 2025 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · have hπpos : 0 < Real.pi := Real.pi_pos
          linarith
        · field_simp
          nlinarith [Real.pi_pos]
      exact Real.cos_pos_of_mem_Ioo hmem
    linarith
  have cos_alpha_mul_eq_cos_alpha_iff {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 2024) : Real.cos (α * (d : ℝ)) = Real.cos α ↔ d = 1 ∨ d = 2024 := by
    have hn : (2025 : ℝ) ≠ 0 := by norm_num
    have hπ_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcop : IsCoprime (1012 : ℤ) (2025 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      norm_num
    constructor
    · intro hcos
      rcases Real.cos_eq_cos_iff.mp hcos with ⟨k, hcase | hcase⟩
      ·
        dsimp [α] at hcase
        field_simp [hn, hπ_ne] at hcase

        have h_eq_real : (1012 : ℝ) * (1 - (d : ℝ)) = (2025 : ℝ) * (k : ℝ) := by
          linarith
        have h_eq_int : (1012 : ℤ) * ((1 : ℤ) - (d : ℤ)) = (2025 : ℤ) * k := by
          exact_mod_cast h_eq_real
        have h_div : (2025 : ℤ) ∣ (1012 : ℤ) * ((1 : ℤ) - (d : ℤ)) := by
          rw [h_eq_int]
          exact ⟨k, by ring⟩
        have h_div' : (2025 : ℤ) ∣ (1 : ℤ) - (d : ℤ) :=
          hcop.symm.dvd_of_dvd_mul_left h_div
        omega
      ·
        dsimp [α] at hcase
        field_simp [hn, hπ_ne] at hcase

        have h_eq_real : (1012 : ℝ) * (1 + (d : ℝ)) = (2025 : ℝ) * (k : ℝ) := by
          linarith
        have h_eq_int : (1012 : ℤ) * ((1 : ℤ) + (d : ℤ)) = (2025 : ℤ) * k := by
          exact_mod_cast h_eq_real
        have h_div : (2025 : ℤ) ∣ (1012 : ℤ) * ((1 : ℤ) + (d : ℤ)) := by
          rw [h_eq_int]
          exact ⟨k, by ring⟩
        have h_div' : (2025 : ℤ) ∣ (1 : ℤ) + (d : ℤ) :=
          hcop.symm.dvd_of_dvd_mul_left h_div
        omega
    · rintro (rfl | rfl)
      ·
        ring
      ·
        have h : α * (2024 : ℝ) = -(α - 2 * Real.pi * (1012 : ℝ)) := by
          dsimp [α]
          ring
        have hcast : ((2024 : ℕ) : ℝ) = (2024 : ℝ) := by simp
        have hgoal : Real.cos (α * ((2024 : ℕ) : ℝ)) = Real.cos α := by
          rw [hcast]
          rw [h]
          rw [Real.cos_neg]
          have htemp : α - 2 * Real.pi * (1012 : ℝ) = α - ((1012 : ℝ) * (2 * Real.pi)) := by ring
          rw [htemp]
          exact Real.cos_sub_int_mul_two_pi α (1012 : ℤ)
        exact hgoal

  have hn : (2025 : ℝ) ≠ 0 := by norm_num
  have hπ_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcop : IsCoprime (1012 : ℤ) (2025 : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  let s := Real.sqrt (-Real.cos α)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_ne_zero : s ≠ 0 := by linarith
  have hs_sq : s ^ 2 = -Real.cos α := Real.sq_sqrt (by linarith)

  let u : Fin 2025 → (Fin 3 → ℝ) := λ i =>
    λ j =>
      match j with
      | 0 => s
      | 1 => Real.cos (α * (i.val : ℝ))
      | 2 => Real.sin (α * (i.val : ℝ))
  refine ⟨u, ?_, ?_, ?_⟩
  ·
    intro i
    intro h
    have h0 := congr_fun h 0
    simp [u] at h0
    exact hs_ne_zero h0
  ·
    intro i j hij
    have h_lt_val : (i.val : ℕ) < j.val := (Fin.lt_def.mp hij)
    have d_pos : 1 ≤ j.val - i.val := by
      omega
    have d_le : j.val - i.val ≤ 2024 := by
      have hi : i.val ≤ 2024 := by
        have hi' := i.2
        omega
      have hj : j.val ≤ 2024 := by
        have hj' := j.2
        omega
      omega
    set d := j.val - i.val with hd

    have hdot : dotProduct (u i) (u j) = -Real.cos α + Real.cos (α * (d : ℝ)) := by
      dsimp [u]
      simp [dotProduct, Fin.sum_univ_three, s, d]
      have h_sq : s * s = s ^ 2 := by ring
      rw [h_sq, hs_sq]
      have h_trig : Real.cos (α * (i.val : ℝ)) * Real.cos (α * (j.val : ℝ)) + Real.sin (α * (i.val : ℝ)) * Real.sin (α * (j.val : ℝ)) = Real.cos (α * ((j.val : ℝ) - (i.val : ℝ))) := by
        calc
          Real.cos (α * (i.val : ℝ)) * Real.cos (α * (j.val : ℝ)) + Real.sin (α * (i.val : ℝ)) * Real.sin (α * (j.val : ℝ)) = Real.cos (α * (i.val : ℝ) - α * (j.val : ℝ)) := by rw [Real.cos_sub]
          _ = Real.cos (α * ((i.val : ℝ) - (j.val : ℝ))) := by ring
          _ = Real.cos (-(α * ((j.val : ℝ) - (i.val : ℝ)))) := by ring
          _ = Real.cos (α * ((j.val : ℝ) - (i.val : ℝ))) := by rw [Real.cos_neg]

      have hcast_d : (d : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
        rw [hd]
        have hle : i.val ≤ j.val := by omega
        simp [Nat.cast_sub hle]
      rw [hcast_d]

      have htemp := congrArg (fun t : ℝ => -Real.cos α + t) h_trig
      simpa [add_assoc] using htemp

    rw [hdot]

    constructor
    · intro hzero
      have hcos_eq : Real.cos (α * (d : ℝ)) = Real.cos α := by
        linarith

      rcases (cos_alpha_mul_eq_cos_alpha_iff d_pos d_le).mp hcos_eq with (hd1 | hd2024)
      · left; exact hd1
      · right; exact hd2024
    · rintro (hd1 | hd2024)
      ·
        rw [hd1]

        simp
      ·
        rw [hd2024]

        have hcos_eq : Real.cos (α * (2024 : ℝ)) = Real.cos α := by
          have hd_pos' : 1 ≤ (2024 : ℕ) := by omega
          have hd_le' : (2024 : ℕ) ≤ 2024 := by omega
          exact ((cos_alpha_mul_eq_cos_alpha_iff hd_pos' hd_le').mpr (Or.inr rfl))
        have hcast2024 : ((2024 : ℕ) : ℝ) = (2024 : ℝ) := by simp
        rw [hcast2024, hcos_eq]
        simp
  ·
    intro i j hij_ne
    intro h_ex
    rcases h_ex with ⟨c, hc⟩

    have h_first : s = c * s := by
      have h0 := congr_fun hc 0
      simp [u] at h0
      exact h0

    have hc_one : c = 1 := by
      apply mul_right_cancel₀ hs_ne_zero
      calc
        c * s = s := by rw [← h_first]
        _ = 1 * s := by simp

    have h_uj_ui : u j = u i := by
      rw [hc_one] at hc
      simpa [one_smul] using hc

    have hcos_eq : Real.cos (α * (j.val : ℝ)) = Real.cos (α * (i.val : ℝ)) := by
      have h1 := congr_fun h_uj_ui 1
      simp [u] at h1
      exact h1
    have hsin_eq : Real.sin (α * (j.val : ℝ)) = Real.sin (α * (i.val : ℝ)) := by
      have h2 := congr_fun h_uj_ui 2
      simp [u] at h2
      exact h2

    have h_exists_int : ∃ n : ℤ, (α * (j.val : ℝ)) = (α * (i.val : ℝ)) + (n : ℝ) * (2 * Real.pi) := by
      have hcos_sub : Real.cos (α * (j.val : ℝ) - α * (i.val : ℝ)) = 1 := by
        rw [Real.cos_sub, hcos_eq, hsin_eq]
        calc
          Real.cos (α * (i.val : ℝ)) * Real.cos (α * (i.val : ℝ)) + Real.sin (α * (i.val : ℝ)) * Real.sin (α * (i.val : ℝ)) =
            Real.cos (α * (i.val : ℝ)) ^ 2 + Real.sin (α * (i.val : ℝ)) ^ 2 := by ring
          _ = 1 := by rw [Real.cos_sq_add_sin_sq]
      rcases (Real.cos_eq_one_iff (α * (j.val : ℝ) - α * (i.val : ℝ))).mp hcos_sub with ⟨n, hn⟩

      refine ⟨n, ?_⟩
      linarith
    rcases h_exists_int with ⟨n, hn⟩

    have h_eq_real : α * ((j.val : ℝ) - (i.val : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
      linarith

    have h_eq_int : (1012 : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) = n * (2025 : ℤ) := by

      dsimp [α] at h_eq_real
      field_simp [hn, hπ_ne] at h_eq_real

      have h' : (1012 : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) = (2025 : ℤ) * n := by exact_mod_cast h_eq_real
      simpa [mul_comm] using h'

    have h_div : (2025 : ℤ) ∣ (1012 : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) := by
      rw [h_eq_int]
      exact ⟨n, by ring⟩
    have h_div' : (2025 : ℤ) ∣ (j.val : ℤ) - (i.val : ℤ) :=
      hcop.symm.dvd_of_dvd_mul_left h_div

    have h_diff_ne_zero : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by
      intro hzero
      have heq : j.val = i.val := by
        omega
      apply hij_ne

      exact Fin.ext heq.symm
    have h_abs_le : -(2024 : ℤ) ≤ (j.val : ℤ) - (i.val : ℤ) ∧ (j.val : ℤ) - (i.val : ℤ) ≤ 2024 := by
      have hi : i.val ≤ 2024 := by
        have hi' := i.2
        omega
      have hj : j.val ≤ 2024 := by
        have hj' := j.2
        omega
      omega

    omega

@[blueprint (statement :=                                                                        )]
lemma mem_S_three : 3 ∈ S := by
  rcases exists_vectors with ⟨u, hu_nonzero, h_orth, h_no_mult⟩
  refine ⟨λ i => Matrix.vecMulVec (u i) (u i), ?_⟩
  intro i j hij
  by_cases hij_eq : i = j
  · subst hij_eq; simp
  · have hij_lt : i < j := by
      have h_val_le : i.val ≤ j.val := by simpa using hij
      have h_val_ne : i.val ≠ j.val := by
        intro h; apply hij_eq; exact Fin.ext h
      have h_val_lt : i.val < j.val := Nat.lt_of_le_of_ne h_val_le h_val_ne
      simpa using h_val_lt
    have h_orth_iff := h_orth i j hij_lt
    constructor
    · intro h_comm
      rcases (vecMulVec_comm_iff (u i) (u j) (hu_nonzero i) (hu_nonzero j)).mp h_comm with (h_dot | h_mul)
      · rcases (h_orth_iff.mp h_dot) with (h | h)
        · simp [h]
        · simp [h]
      · rcases h_mul with ⟨c, hc⟩
        exfalso
        exact h_no_mult i j hij_eq ⟨c, hc⟩
    · intro h_mem
      have h_cases : j.val - i.val = 1 ∨ j.val - i.val = 2024 := by
        have hmem_set : j.val - i.val ∈ ({0, 1, 2024} : Set ℕ) := h_mem
        have h_cases0 : j.val - i.val = 0 ∨ j.val - i.val = 1 ∨ j.val - i.val = 2024 := by
          simpa using hmem_set
        rcases h_cases0 with (h0|h1|h2024)
        · exfalso
          have h_pos : j.val - i.val ≠ 0 := (Nat.sub_pos_of_lt (by simpa using hij_lt)).ne'
          exact h_pos h0
        · exact Or.inl h1
        · exact Or.inr h2024
      rcases h_cases with (h | h)
      · have h_dot : dotProduct (u i) (u j) = 0 := (h_orth_iff.mpr (Or.inl h))
        exact (vecMulVec_comm_iff _ _ (hu_nonzero i) (hu_nonzero j)).mpr (Or.inl h_dot)
      · have h_dot : dotProduct (u i) (u j) = 0 := (h_orth_iff.mpr (Or.inr h))
        exact (vecMulVec_comm_iff _ _ (hu_nonzero i) (hu_nonzero j)).mpr (Or.inl h_dot)

@[blueprint (statement :=                                                                                                                                               )]
lemma centralizer_comm (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ¬ ∃ c : ℝ, M = c • 1)
    (N P : Matrix (Fin 2) (Fin 2) ℝ) (hNM : N * M = M * N) (hPM : P * M = M * P) : N * P = P * N := by

  have hmem_span : ∀ (X : Matrix (Fin 2) (Fin 2) ℝ), X * M = M * X → ∃ (a b : ℝ), X = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M := by
    intro X hXM

    have h00 : (X * M) 0 0 = (M * X) 0 0 := by simpa using congrArg (fun Y => Y 0 0) hXM
    have h01 : (X * M) 0 1 = (M * X) 0 1 := by simpa using congrArg (fun Y => Y 0 1) hXM
    have h10 : (X * M) 1 0 = (M * X) 1 0 := by simpa using congrArg (fun Y => Y 1 0) hXM
    have h11 : (X * M) 1 1 = (M * X) 1 1 := by simpa using congrArg (fun Y => Y 1 1) hXM
    have hnm := Matrix.two_mul_expl X M
    have hmn := Matrix.two_mul_expl M X
    rcases hnm with ⟨hnm00, hnm01, hnm10, hnm11⟩
    rcases hmn with ⟨hmn00, hmn01, hmn10, hmn11⟩
    rw [hnm00, hmn00] at h00
    rw [hnm01, hmn01] at h01
    rw [hnm10, hmn10] at h10
    rw [hnm11, hmn11] at h11
    have h_eq1 : X 0 1 * M 1 0 - M 0 1 * X 1 0 = 0 := by linarith
    have h_eq2 : X 0 0 * M 0 1 + X 0 1 * (M 1 1 - M 0 0) - M 0 1 * X 1 1 = 0 := by linarith
    have h_eq3 : X 1 0 * (M 0 0 - M 1 1) + X 1 1 * M 1 0 - M 1 0 * X 0 0 = 0 := by linarith
    by_cases hb : M 0 1 ≠ 0
    ·
      set β := X 0 1 / M 0 1 with hβdef
      set α := X 0 0 - β * M 0 0 with hαdef
      have hX00 : X 0 0 = α + β * M 0 0 := by
        dsimp [α]; ring
      have hX01 : X 0 1 = β * M 0 1 := by
        dsimp [β]; field_simp [hb]
      have hX10 : X 1 0 = β * M 1 0 := by
        have h_eq1' : X 0 1 * M 1 0 = M 0 1 * X 1 0 := by linarith
        calc
          X 1 0 = (X 0 1 * M 1 0) / M 0 1 := by
            apply (eq_div_iff_mul_eq hb).mpr
            rw [mul_comm, ← h_eq1', mul_comm]
          _ = β * M 1 0 := by rw [hβdef]; ring
      have hX11 : X 1 1 = α + β * M 1 1 := by
        dsimp [α, β]
        have htemp : X 1 1 = X 0 0 + (X 0 1 / M 0 1) * (M 1 1 - M 0 0) := by
          have h_eq2' : M 0 1 * (X 0 0 - X 1 1) = X 0 1 * (M 0 0 - M 1 1) := by linarith
          field_simp [hb]
          nlinarith
        rw [htemp]; ring
      exact ⟨α, β, Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hX00, hX01, hX10, hX11, Matrix.smul_apply, Matrix.add_apply]⟩
    ·
      have hb0 : M 0 1 = 0 := not_not.mp hb
      rw [hb0] at h_eq1 h_eq2

      have h_eq1' : X 0 1 * M 1 0 = 0 := by linarith
      by_cases hc : M 1 0 ≠ 0
      ·
        have hX01 : X 0 1 = 0 := by
          rcases eq_zero_or_eq_zero_of_mul_eq_zero h_eq1' with (h | h)
          · exact h
          · exact absurd h hc
        set β := X 1 0 / M 1 0 with hβdef
        set α := X 0 0 - β * M 0 0 with hαdef
        have hX00 : X 0 0 = α + β * M 0 0 := by
          dsimp [α]; ring
        have hX10 : X 1 0 = β * M 1 0 := by
          dsimp [β]; field_simp [hc]
        have hX01' : X 0 1 = β * M 0 1 := by
          rw [hX01, hb0, mul_zero]
        have hX11 : X 1 1 = α + β * M 1 1 := by
          dsimp [α, β]
          have htemp : X 1 1 = X 0 0 + (X 1 0 / M 1 0) * (M 1 1 - M 0 0) := by
            have h_eq3' : M 1 0 * (X 1 1 - X 0 0) = X 1 0 * (M 1 1 - M 0 0) := by linarith
            field_simp [hc]
            nlinarith
          rw [htemp]; ring
        exact ⟨α, β, Matrix.ext fun i j => by
          fin_cases i <;> fin_cases j <;> simp [hX00, hX10, hX01', hX11, Matrix.smul_apply, Matrix.add_apply]⟩
      ·
        have hc0 : M 1 0 = 0 := not_not.mp hc
        rw [hc0] at h_eq3

        have hM_diag : M 0 0 ≠ M 1 1 := by
          intro h_eq
          apply hM
          refine ⟨M 0 0, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hb0, hc0, h_eq]
        have hX01 : X 0 1 = 0 := by

          have htemp : X 0 1 * (M 1 1 - M 0 0) = 0 := by
            simpa [mul_zero, zero_mul, add_zero] using h_eq2
          rcases eq_zero_or_eq_zero_of_mul_eq_zero htemp with (h | h)
          · exact h
          · exact absurd h (sub_ne_zero.mpr (Ne.symm hM_diag))
        have hX10 : X 1 0 = 0 := by

          have htemp : X 1 0 * (M 0 0 - M 1 1) = 0 := by
            simpa [mul_zero, zero_mul, add_zero] using h_eq3
          rcases eq_zero_or_eq_zero_of_mul_eq_zero htemp with (h | h)
          · exact h
          · exact absurd h (sub_ne_zero.mpr hM_diag)
        set β := (X 1 1 - X 0 0) / (M 1 1 - M 0 0) with hβdef
        set α := X 0 0 - β * M 0 0 with hαdef
        have h_den_ne_zero : M 1 1 - M 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hM_diag)
        have hX00 : X 0 0 = α + β * M 0 0 := by
          dsimp [α]; ring
        have hX11 : X 1 1 = α + β * M 1 1 := by
          dsimp [α, β]
          field_simp [h_den_ne_zero]
          ring
        have hX01' : X 0 1 = β * M 0 1 := by
          rw [hX01, hb0, mul_zero]
        have hX10' : X 1 0 = β * M 1 0 := by
          rw [hX10, hc0, mul_zero]
        exact ⟨α, β, Matrix.ext fun i j => by
          fin_cases i <;> fin_cases j <;> simp [hX00, hX11, hX01', hX10', Matrix.smul_apply, Matrix.add_apply]⟩
  rcases hmem_span N hNM with ⟨a, b, hN⟩
  rcases hmem_span P hPM with ⟨c, d, hP⟩
  rw [hN, hP]
  simp only [mul_add, add_mul, smul_mul_smul, Matrix.one_mul, Matrix.mul_one]
  simp [mul_comm, add_comm, add_left_comm, add_assoc]

@[blueprint (statement :=                                                                                   )]
lemma not_mem_S_two : 2 ∉ S := by
  intro h
  rcases h with ⟨A, hA⟩
  let i0 : Fin 2025 := ⟨0, by decide⟩
  let i1 : Fin 2025 := ⟨1, by decide⟩
  let i2 : Fin 2025 := ⟨2, by decide⟩
  have h01 : A i0 * A i1 = A i1 * A i0 := by
    have hmem : i1.val - i0.val ∈ ({0, 1, 2024} : Set ℕ) := by
      have hdiff : i1.val - i0.val = 1 := by decide
      simp [hdiff]
    exact (hA i0 i1 (by decide)).mpr hmem
  have h12 : A i1 * A i2 = A i2 * A i1 := by
    have hmem : i2.val - i1.val ∈ ({0, 1, 2024} : Set ℕ) := by
      have hdiff : i2.val - i1.val = 1 := by decide
      simp [hdiff]
    exact (hA i1 i2 (by decide)).mpr hmem
  have h02_not : A i0 * A i2 ≠ A i2 * A i0 := by
    intro h_eq
    have hmem := (hA i0 i2 (by decide)).mp h_eq
    have h_diff : i2.val - i0.val = 2 := by decide
    have h_not_mem : (2 : ℕ) ∉ ({0, 1, 2024} : Set ℕ) := by decide
    rw [h_diff] at hmem
    exact h_not_mem hmem
  by_cases h_scalar : ∃ c : ℝ, A i1 = c • 1
  · rcases h_scalar with ⟨c, hc⟩
    let i3 : Fin 2025 := ⟨3, by decide⟩
    have h13_comm : A i1 * A i3 = A i3 * A i1 := by
      rw [hc]
      simp
    have h13_not_comm : A i1 * A i3 ≠ A i3 * A i1 := by
      intro h_eq
      have hmem := (hA i1 i3 (by decide)).mp h_eq
      have h_diff : i3.val - i1.val = 2 := by decide
      have h_not_mem : (2 : ℕ) ∉ ({0, 1, 2024} : Set ℕ) := by decide
      rw [h_diff] at hmem
      exact h_not_mem hmem
    exact h13_not_comm h13_comm
  · have h_cent_comm : A i0 * A i2 = A i2 * A i0 :=
      centralizer_comm (A i1) h_scalar (A i0) (A i2) h01 h12.symm
    exact h02_not h_cent_comm

@[blueprint (statement :=                                                                                   )]
lemma not_mem_S_zero : 0 ∉ S := by
  intro h
  rcases h with ⟨A, hA⟩
  have hcomm : ∀ i j, A i * A j = A j * A i := by
    intro i j; exact Subsingleton.elim _ _
  let i0 : Fin 2025 := ⟨0, by decide⟩
  let i2 : Fin 2025 := ⟨2, by decide⟩
  have h02_comm : A i0 * A i2 = A i2 * A i0 := hcomm i0 i2
  have h02_not_mem : i2.val - i0.val ∉ ({0, 1, 2024} : Set ℕ) := by
    have hdiff : i2.val - i0.val = 2 := by decide
    have h_not_mem : (2 : ℕ) ∉ ({0, 1, 2024} : Set ℕ) := by decide
    rw [hdiff]
    exact h_not_mem
  have h02_equiv := (hA i0 i2 (by decide)).mp h02_comm
  exact h02_not_mem h02_equiv

@[blueprint (statement :=                                                                                   )]
lemma not_mem_S_one : 1 ∉ S := by
  intro h
  rcases h with ⟨A, hA⟩
  have hcomm : ∀ i j, A i * A j = A j * A i := by
    intro i j
    ext k l
    fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, mul_comm]
  let i0 : Fin 2025 := ⟨0, by decide⟩
  let i2 : Fin 2025 := ⟨2, by decide⟩
  have h02_comm : A i0 * A i2 = A i2 * A i0 := hcomm i0 i2
  have h02_not_mem : i2.val - i0.val ∉ ({0, 1, 2024} : Set ℕ) := by
    have hdiff : i2.val - i0.val = 2 := by decide
    have h_not_mem : (2 : ℕ) ∉ ({0,1,2024} : Set ℕ) := by decide
    rw [hdiff]
    exact h_not_mem
  have h02_equiv := (hA i0 i2 (by decide)).mp h02_comm
  exact h02_not_mem h02_equiv

@[blueprint (statement :=                                 )]
lemma minimal_lemma : ∀ k, k ∈ S → 3 ≤ k := by
  intro k hk
  by_contra! hlt
  have hk_lt_3 : k < 3 := by omega
  have h_not_mem : k ∉ S := by
    interval_cases k
    · exact not_mem_S_zero
    · exact not_mem_S_one
    · exact not_mem_S_two
  exact h_not_mem hk

@[blueprint (statement :=                                    )]
theorem putnam_2025_a4 :
  IsLeast {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))}
  putnam_2025_a4_solution :=
by
  have hmem : putnam_2025_a4_solution ∈ {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))} := by
    simpa [S] using mem_S_three
  have hmin : ∀ k, k ∈ {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))} → putnam_2025_a4_solution ≤ k := by
    intro k hk
    simpa [S] using minimal_lemma k hk
  exact And.intro hmem hmin
