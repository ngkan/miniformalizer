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
      have h_eq00_simp : (A 0 1) * (B 1 0) = 0 := by
        simpa [hb0] using h_eq00
      have h_eq00'_simp : (C 0 1) * (B 1 0) = 0 := by
        simpa [hb0] using h_eq00'
      have hy1 : A 0 1 = 0 := by
        rcases mul_eq_zero.mp h_eq00_simp with (h | h)
        · exact h
        · exfalso; exact hc h
      have hy2 : C 0 1 = 0 := by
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
      have hc0 : B 1 0 = 0 := by simpa using hc
      rw [hc0] at h_eq00 h_eq10 h_eq00' h_eq10'

      have h_ne : B 0 0 ≠ B 1 1 := by
        intro h_eq
        apply hB_not_scalar (B 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h_eq, hb0, hc0]
      have hy1 : A 0 1 = 0 := by
        have htemp : (A 0 1) * (B 0 0 - B 1 1) = 0 := by linarith
        rcases mul_eq_zero.mp htemp with (h | h)
        · exact h
        · exfalso; exact h_ne (by linarith)
      have hz1 : A 1 0 = 0 := by
        have htemp : (A 1 0) * (B 1 1 - B 0 0) = 0 := by linarith
        rcases mul_eq_zero.mp htemp with (h | h)
        · exact h
        · exfalso; exact h_ne (by linarith)
      have hy2 : C 0 1 = 0 := by
        have htemp : (C 0 1) * (B 0 0 - B 1 1) = 0 := by linarith
        rcases mul_eq_zero.mp htemp with (h | h)
        · exact h
        · exfalso; exact h_ne (by linarith)
      have hz2 : C 1 0 = 0 := by
        have htemp : (C 1 0) * (B 1 1 - B 0 0) = 0 := by linarith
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

    have h_dot_self_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : dotProduct x x > 0 := by
      have hnonneg : 0 ≤ dotProduct x x := Finset.sum_nonneg (λ i _ => mul_self_nonneg (x i))
      by_contra! hle
      have hzero : dotProduct x x = 0 := by linarith
      have hsumzero : ∑ i : Fin 3, x i * x i = 0 := by simpa [dotProduct] using hzero
      have h_nonneg : ∀ i, 0 ≤ x i * x i := λ i => mul_self_nonneg _
      have h_all_sq_zero : ∀ i, x i * x i = 0 := by
        intro i
        exact ((Finset.sum_eq_zero_iff_of_nonneg (λ i hi => h_nonneg i)).mp hsumzero i (Finset.mem_univ i))
      apply hx
      ext i
      exact mul_self_eq_zero.mp (h_all_sq_zero i)

    have h_exists_vector : ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0) (Z : Finset (Fin 3 → ℝ)),
        (∀ z ∈ Z, ¬ ∃ (r : ℝ), z = r • v) →
        ∃ w : Fin 3 → ℝ, dotProduct v w = 0 ∧ w ≠ 0 ∧ (∀ z ∈ Z, dotProduct z w ≠ 0) ∧ (∀ z ∈ Z, ¬ ∃ (r : ℝ), w = r • z) := by
      intro v hv Z hZ

      let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := {
        toFun := λ w => dotProduct v w
        map_add' := by
          intro x y; simp [dotProduct, Pi.add_apply, Finset.sum_add_distrib, mul_add]
        map_smul' := by
          intro c x; simp [dotProduct, Pi.smul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (λ i hi => ?_)
          ring
      }
      let V : Subspace ℝ (Fin 3 → ℝ) := LinearMap.ker φ
      have hv_phi_ne_zero : φ v ≠ 0 := by
        dsimp [φ]; exact ne_of_gt (h_dot_self_pos hv)

      let ψ (z : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := {
        toFun := λ w => dotProduct z w
        map_add' := by
          intro x y; simp [dotProduct, Pi.add_apply, Finset.sum_add_distrib, mul_add]
        map_smul' := by
          intro c x; simp [dotProduct, Pi.smul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (λ i hi => ?_)
          ring
      }

      have h_mul_div_comm (a b d : ℝ) (hd : d ≠0) : (a/d) * b = (b/d) * a := by
        field_simp [hd]

      let Wz (z : Fin 3 → ℝ) : Submodule ℝ (↥V) := (LinearMap.ker (ψ z)).comap V.subtype

      let Uz (z : Fin 3 → ℝ) : Submodule ℝ (↥V) := (Submodule.span ℝ {z}).comap V.subtype

      have hWz_proper (z : Fin 3 → ℝ) (hz : ¬ ∃ (r : ℝ), z = r • v) : Wz z ≠ ⊤ := by
        intro hWtop

        have h_ker_subset : LinearMap.ker φ ≤ LinearMap.ker (ψ z) := by
          intro w hw
          have hwV : w ∈ V := hw
          let w' : V := ⟨w, hwV⟩
          have hmem : w' ∈ Wz z := by rw [hWtop]; exact Submodule.mem_top
          have := Submodule.mem_comap.mp hmem
          have hmem' : w ∈ LinearMap.ker (ψ z) := by
            simpa [Wz, Submodule.coe_subtype] using this
          simpa [LinearMap.mem_ker] using hmem'

        set r := (ψ z) v / φ v with hr_def
        have h_proportional : ψ z = r • φ := by
          apply LinearMap.ext; intro x
          set α := φ x / φ v with hα
          set u := x - α • v with hu
          have hu_V : u ∈ V := by
            have : dotProduct v (x - ((φ x) / φ v) • v) =0 := by
              rw [dotProduct_sub, dotProduct_smul]
              simp
              field_simp [hv_phi_ne_zero]
              dsimp [φ]
              ring
            simpa [V, φ, u, α] using this
          calc
            (ψ z) x = (ψ z) (α • v + u) := by dsimp [u]; ring
            _ = α * (ψ z) v + (ψ z) u := by rw [(ψ z).map_add, (ψ z).map_smul]; simp
            _ = α * (ψ z) v := by rw [h_ker_subset hu_V, add_zero]
            _ = (φ x / φ v) * (ψ z) v := rfl
            _ = r * φ x := by
              rw [hr_def]
              exact h_mul_div_comm (φ x) ((ψ z) v) (φ v) hv_phi_ne_zero

        have hz_eq_rv : z = r • v := by
          ext i
          let b_i : Fin 3 → ℝ := λ j => if j=i then 1 else 0
          have hz_i : (ψ z) b_i = z i := by
            dsimp [ψ, dotProduct, b_i]
            fin_cases i <;> simp [Fin.sum_univ_three]
          have hφ_i : φ b_i = v i := by
            dsimp [φ, dotProduct, b_i]
            fin_cases i <;> simp [Fin.sum_univ_three]
          have h_eq := congrArg (fun f => f b_i) h_proportional
          simp [hz_i, hφ_i, LinearMap.smul_apply] at h_eq
          exact h_eq
        exact hz ⟨r, hz_eq_rv⟩

      have hUz_proper (z : Fin 3 → ℝ) : Uz z ≠ ⊤ := by
        intro hUtop

        have hV_exists_two : ∃ w1 w2 : Fin 3 → ℝ, dotProduct v w1 =0 ∧ dotProduct v w2 =0 ∧
            ∀ a b : ℝ, a • w1 + b • w2 =0 → a =0 ∧ b =0 := by

          by_cases h0 : v 0 ≠ 0
          · refine ⟨fun i => if i = 0 then -v 1 else if i = 1 then v 0 else 0,
                    fun i => if i = 0 then -v 2 else if i = 2 then v 0 else 0, ?_, ?_, ?_⟩
            · simp [dotProduct, Fin.sum_univ_three]; ring_nf
            · simp [dotProduct, Fin.sum_univ_three]; ring_nf
            · intro a b hsum
              have h0' := congr_fun hsum 0
              have h1' := congr_fun hsum 1
              have h2' := congr_fun hsum 2

              have hc0 : a * (-v 1) + b * (-v 2) = 0 := by
                simpa [Pi.add_apply, Pi.smul_apply] using h0'
              have hc1 : a * v 0 + b * 0 = 0 := by
                simpa [Pi.add_apply, Pi.smul_apply] using h1'
              have hc2 : a * 0 + b * v 0 = 0 := by
                simpa [Pi.add_apply, Pi.smul_apply] using h2'
              have ha0 : a =0 := by
                have : a * v 0 =0 := by linarith
                rcases eq_zero_or_eq_zero_of_mul_eq_zero this with (ha | hv0)
                · exact ha
                · exfalso; exact h0 hv0
              have hb0 : b =0 := by
                have : b * v 0 =0 := by linarith
                rcases eq_zero_or_eq_zero_of_mul_eq_zero this with (hb | hv0)
                · exact hb
                · exfalso; exact h0 hv0
              exact ⟨ha0, hb0⟩
          ·
            have h0' : v 0 =0 := by tauto
            by_cases h1 : v 1 ≠0
            · refine ⟨λ i => if i =1 then -v 2 else if i =2 then v 1 else 0,
                      λ i => if i =0 then 1 else 0, ?_, ?_, ?_⟩
              · simp [dotProduct, Fin.sum_univ_three, h0']; ring
              · simp [dotProduct, Fin.sum_univ_three, h0']
              · intro a b hsum
                have h0'' := congr_fun hsum 0
                have h1'' := congr_fun hsum 1
                have h2'' := congr_fun hsum 2

                have hc0 : a * 0 + b * 1 = 0 := by
                  simpa [Pi.add_apply, Pi.smul_apply] using h0''
                have hc1 : a * (-v 2) + b * 0 =0 := by
                  simpa [Pi.add_apply, Pi.smul_apply] using h1''
                have hc2 : a * v 1 + b * 0 =0 := by
                  simpa [Pi.add_apply, Pi.smul_apply] using h2''

                have hb0 : b = 0 := by linarith
                by_cases h2 : v 2 = 0
                ·
                  have ha0 : a = 0 := by
                    have : a * v 1 = 0 := by linarith
                    rcases eq_zero_or_eq_zero_of_mul_eq_zero this with (ha | hv1)
                    · exact ha
                    · exfalso; exact h1 hv1
                  exact ⟨ha0, hb0⟩
                ·
                  have ha0 : a = 0 := by
                    have : a * (-v 2) = 0 := by linarith
                    rcases eq_zero_or_eq_zero_of_mul_eq_zero this with (ha | hnegv2)
                    · exact ha
                    · exfalso; exact h2 (neg_eq_zero.mp hnegv2)
                  exact ⟨ha0, hb0⟩
            ·
              have h1' : v 1 =0 := by tauto
              have h2' : v 2 ≠0 := by
                intro hzero; apply hv; ext i; fin_cases i <;> simp [h0', h1', hzero]
              refine ⟨λ i => if i =0 then 1 else 0,
                        λ i => if i =1 then 1 else 0, ?_, ?_, ?_⟩
              · simp [dotProduct, Fin.sum_univ_three, h0', h1']
              · simp [dotProduct, Fin.sum_univ_three, h0', h1']
              · intro a b hsum
                have h00 := congr_fun hsum 0
                have h11 := congr_fun hsum 1
                simp at h00 h11
                exact ⟨by linarith, by linarith⟩
        rcases hV_exists_two with ⟨w1, w2, hdot1, hdot2, hindep⟩
        have hw1_V : w1 ∈ V := by
          dsimp [V, φ]; simpa [hdot1] using Submodule.mem_ker.mpr hdot1
        have hw2_V : w2 ∈ V := by
          dsimp [V, φ]; simpa [hdot2] using Submodule.mem_ker.mpr hdot2

        have hw1_span : (⟨w1, hw1_V⟩ : V) ∈ Uz z := by rw [hUtop]; exact Submodule.mem_top
        have hw2_span : (⟨w2, hw2_V⟩ : V) ∈ Uz z := by rw [hUtop]; exact Submodule.mem_top
        have hw1_in_span : w1 ∈ Submodule.span ℝ ({z} : Set (Fin 3 → ℝ)) := by
          have := Submodule.mem_comap.mp hw1_span
          simpa [Uz, Submodule.coe_subtype] using this
        have hw2_in_span : w2 ∈ Submodule.span ℝ ({z} : Set (Fin 3 → ℝ)) := by
          have := Submodule.mem_comap.mp hw2_span
          simpa [Uz, Submodule.coe_subtype] using this
        rcases Submodule.mem_span_singleton.mp hw1_in_span with ⟨a, ha⟩
        rcases Submodule.mem_span_singleton.mp hw2_in_span with ⟨b, hb⟩

        have hzero : (b:ℝ) • w1 + (-a:ℝ) • w2 =0 := by
          rw [← ha, ← hb, smul_smul, smul_smul]
          simp [mul_comm, mul_left_comm]
        rcases hindep b (-a) hzero with ⟨hb0, hneg_a0⟩
        have ha0 : a =0 := by linarith

        rw [ha0] at ha
        have hw1_zero : w1 =0 := by simpa using ha.symm

        have hw1_nonzero : w1 ≠0 := by
          intro hzero_w1

          have htest : (1:ℝ) • w1 + (0:ℝ) • w2 =0 := by simp [hzero_w1]
          rcases hindep 1 0 htest with ⟨h_one, _⟩
          linarith
        exact hw1_nonzero hw1_zero

      let s : Finset (Submodule ℝ (↥V)) :=
        (Finset.image (λ z : Fin 3 → ℝ => Wz z) Z) ∪ (Finset.image (λ z : Fin 3 → ℝ => Uz z) Z)
      have hs_top_not_mem : ⊤ ∉ s := by
        intro htop_mem
        rcases Finset.mem_union.mp htop_mem with (h | h)
        · rcases Finset.mem_image.mp h with ⟨z, hz, h_eq⟩
          exact hWz_proper z (hZ z hz) h_eq
        · rcases Finset.mem_image.mp h with ⟨z, hz, h_eq⟩
          exact hUz_proper z h_eq
      have h_union_not_top : ⋃ p ∈ s, (p : Set (↥V)) ≠ Set.univ :=
        Subspace.biUnion_ne_univ_of_top_notMem hs_top_not_mem
      by_cases hZ_empty : Z = ∅
      ·

        have hV_nonzero : ∃ w ∈ V, w ≠0 := by

          by_cases h0 : v 0 ≠0
          · refine ⟨λ i => if i =0 then -v 1 else if i =1 then v 0 else 0, ?_, ?_⟩
            · dsimp [V, φ]; simp [dotProduct, Fin.sum_univ_three]; ring
            · intro hzero
              have h0' := congr_fun hzero 0
              have h1' := congr_fun hzero 1
              simp at h0' h1'

              exact h0 h1'
          · have h0' : v 0 =0 := by tauto
            by_cases h1 : v 1 ≠0
            · refine ⟨λ i => if i =1 then -v 2 else if i =2 then v 1 else 0, ?_, ?_⟩
              · dsimp [V, φ]; simp [dotProduct, Fin.sum_univ_three, h0']; ring
              · intro hzero
                have h1' := congr_fun hzero 1
                have h2' := congr_fun hzero 2
                simp at h1' h2'

                exact h1 h2'
            · have h1' : v 1 =0 := by tauto
              have h2' : v 2 ≠0 := by
                intro hzero; apply hv; ext i; fin_cases i <;> simp [h0', h1', hzero]
              refine ⟨λ i => if i =0 then 1 else 0, ?_, ?_⟩
              · dsimp [V, φ]; simp [dotProduct, Fin.sum_univ_three, h0', h1']
              · intro hzero; have h := congr_fun hzero 0; simp at h
        rcases hV_nonzero with ⟨w, hwV, hw_nonzero⟩
        have hw_dot_v : dotProduct v w =0 := by
          simpa [V, φ] using hwV
        refine ⟨w, hw_dot_v, hw_nonzero, λ z hz => ?_, λ z hz => ?_⟩
        · exfalso; rw [hZ_empty] at hz; simp at hz
        · exfalso; rw [hZ_empty] at hz; simp at hz
      ·
        have h_s_nonempty : s.Nonempty := by
          rcases Finset.nonempty_iff_ne_empty.mpr hZ_empty with ⟨z, hz⟩
          refine ⟨Wz z, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)⟩
        have h0_in_union : (0 : ↥V) ∈ ⋃ p ∈ s, (p : Set (↥V)) := by
          rcases h_s_nonempty with ⟨p, hp⟩
          apply Set.mem_biUnion (Finset.mem_coe.mpr hp)
          exact p.zero_mem
        have h_exists_w : ∃ w : ↥V, w ∉ ⋃ p ∈ s, (p : Set (↥V)) := by
          by_contra! h_all
          apply h_union_not_top
          rw [Set.eq_univ_iff_forall]
          intro w
          exact h_all w
        rcases h_exists_w with ⟨w, hw_notin⟩
        let w' := (w : Fin 3 → ℝ)
        have hw'_V : w' ∈ V := Submodule.coe_mem w
        have hw'_dot_v : dotProduct v w' =0 := by
          simpa [V, φ] using hw'_V
        have hw'_nonzero : w' ≠0 := by
          intro hzero
          have hzero_val : (w : Fin 3 → ℝ) =0 := hzero
          have hw_zero : (w : V) = (0 : V) := Subtype.ext hzero_val
          apply hw_notin
          rw [hw_zero]
          exact h0_in_union
        have h_not_ortho : ∀ z ∈ Z, dotProduct z w' ≠0 := by
          intro z hz
          intro hdot0
          apply hw_notin
          have hmem : (⟨w', hw'_V⟩ : V) ∈ Wz z := by
            dsimp [Wz]
            apply Submodule.mem_comap.mpr
            have : (V.subtype (⟨w', hw'_V⟩ : V)) = w' := rfl
            rw [this]
            simpa [ψ] using hdot0
          have hx : Wz z ∈ (s : Set (Submodule ℝ (↥V))) :=
            Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
          exact Set.mem_biUnion hx hmem
        have h_not_collinear : ∀ z ∈ Z, ¬ ∃ (r : ℝ), w' = r • z := by
          intro z hz
          intro ⟨r, hr⟩
          apply hw_notin
          have hmem : (⟨w', hw'_V⟩ : V) ∈ Uz z := by
            dsimp [Uz]
            apply Submodule.mem_comap.mpr
            have : (V.subtype (⟨w', hw'_V⟩ : V)) = w' := rfl
            rw [this]
            rw [Submodule.mem_span_singleton]
            exact ⟨r, hr.symm⟩
          have hx : Uz z ∈ (s : Set (Submodule ℝ (↥V))) :=
            Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
          exact Set.mem_biUnion hx hmem
        exact ⟨w', hw'_dot_v, hw'_nonzero, h_not_ortho, h_not_collinear⟩

    let u0 : Fin 3 → ℝ := λ i => if i = 0 then 1 else 0
    have hu0_ne_zero : u0 ≠0 := by
      intro hzero; have h := congr_fun hzero 0; simp [u0] at h

    sorry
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