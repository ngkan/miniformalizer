import Mathlib

open BigOperators Finset Matrix

lemma card_fin_le {n : ℕ} (k : Fin n) : (filter (λ i : Fin n => (i : ℕ) ≤ (k : ℕ)) univ).card = (k : ℕ) + 1 := by
  let f : Fin (k.val + 1) → Fin n := λ i => ⟨i.val, by
    have hk : (k : ℕ) < n := Fin.is_lt k
    have hi : (i : ℕ) ≤ k.val := by
      have hi' := Fin.is_lt i
      omega
    omega⟩
  have h_inj : Function.Injective f := by
    intro x y h
    apply Fin.ext
    have h_val := congr_arg Fin.val h
    simpa [f] using h_val
  have h_image : Finset.image f (univ : Finset (Fin (k.val + 1))) = filter (λ i : Fin n => (i : ℕ) ≤ (k : ℕ)) univ := by
    ext i; constructor
    · intro hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ _
      · have hi' := Fin.is_lt j
        simp [f]
        omega
    · intro hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hi_mem, hi_le⟩
      let j : Fin (k.val +1) := ⟨i.val, by
        have : (i : ℕ) < n := Fin.is_lt i
        omega⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      simp [f, j]
  rw [← h_image, Finset.card_image_of_injective _ h_inj, Finset.card_fin]

lemma card_gt {m : ℕ} (k : Fin (m+3)) : (filter (λ i : Fin (m+3) => (k : ℕ) < (i : ℕ)) (univ : Finset (Fin (m+3)))).card = m+2 - (k : ℕ) := by
  let univ' : Finset (Fin (m+3)) := univ
  have h_total : univ'.card = m+3 := by simp [univ']
  have h_le_card : (filter (λ i : Fin (m+3) => (i : ℕ) ≤ (k : ℕ)) univ').card = (k : ℕ) +1 := card_fin_le k
  have h_disjoint : Disjoint (filter (λ i : Fin (m+3) => (i : ℕ) ≤ (k : ℕ)) univ')
      (filter (λ i : Fin (m+3) => (k : ℕ) < (i : ℕ)) univ') := by
    rw [disjoint_filter]
    intro i hi hle
    omega
  have h_union : filter (λ i : Fin (m+3) => (i : ℕ) ≤ (k : ℕ)) univ' ∪ filter (λ i : Fin (m+3) => (k : ℕ) < (i : ℕ)) univ' = univ' := by
    ext i; simp [univ']; omega
  have h_card_union : card (filter (λ i : Fin (m+3) => (i : ℕ) ≤ (k : ℕ)) univ' ∪ filter (λ i : Fin (m+3) => (k : ℕ) < (i : ℕ)) univ') =
      card (filter (λ i : Fin (m+3) => (i : ℕ) ≤ (k : ℕ)) univ') + card (filter (λ i : Fin (m+3) => (k : ℕ) < (i : ℕ)) univ') :=
    Finset.card_union_of_disjoint h_disjoint
  rw [h_union, h_total, h_le_card] at h_card_union

  have h_card_gt : card (filter (λ i : Fin (m+3) => (k : ℕ) < (i : ℕ)) univ') = (m+3) - ((k : ℕ) +1) := by
    omega
  rw [h_card_gt]
  omega

theorem putnam_2025_b4
    (m : ℕ)
    (A : Matrix (Fin (m +2)) (Fin (m +2)) ℕ)
    (ha : ∀ (i j : Fin (m +2)), (i : ℕ) + (j : ℕ) ≤ m → A i j =0)
    (hb : ∀ (i : Fin (m +1)) (j : Fin (m +2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j +1)
    (hc : ∀ (i : Fin (m +2)) (j : Fin (m +1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) +1)
    (S : ℕ)
    (hS : S = ∑ i : Fin (m +2), ∑ j : Fin (m +2), A i j)
    (N : ℕ)
    (hN : N = #{p : Fin (m +2) × Fin (m +2) | A p.1 p.2 ≠0}) :
    3 * S ≤ (m +4) * N := by

  have add_sub_one_eq (a : ℕ) : a = (if a ≠0 then 1 else 0) + (a -1) := by
    cases a with
    | zero => simp
    | succ a => simp; omega
  have indicator_split (a : ℕ) : (if a ≠0 then 1 else 0) = (if a =1 then 1 else 0) + (if a -1 ≠0 then 1 else 0) := by
    cases a with
    | zero => simp
    | succ a =>
      cases a with
      | zero => simp
      | succ a => simp
  revert S N hS hN
  induction m with
  | zero =>
    intro S hS N hN
    have h00 : A 0 0 =0 := ha 0 0 (by decide)
    have h01_cases : A 0 1 =0 ∨ A 0 1 =1 := by
      have h := hc 0 0
      simpa [h00] using h
    have h10_cases : A 1 0 =0 ∨ A 1 0 =1 := by
      have h := hb 0 0
      simpa [h00] using h
    rcases h01_cases with (h01 | h01)
    · rcases h10_cases with (h10 | h10)
      · have h11_cases : A 1 1 =0 ∨ A 1 1 =1 := by
          have h := hb 0 1
          simpa [h01] using h
        rcases h11_cases with (h11 | h11)
        · subst hS; subst hN
          have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j) =0 := by
            simp [h00, h01, h10, h11]
          have hcard : (#{p : Fin 2 × Fin 2 | A p.1 p.2 ≠0}) =0 := by
            have hset : ({p : Fin 2 × Fin 2 | A p.1 p.2 ≠0} : Finset _) = ∅ := by
              ext ⟨i, j⟩
              fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
            rw [hset]; simp
          rw [hsum, hcard]; try omega
        · subst hS; subst hN
          have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j) =1 := by
            simp [h00, h01, h10, h11]
          have hcard : (#{ p : Fin 2 × Fin 2 | A p.1 p.2 ≠0}) =1 := by
            have hset : ({p : Fin 2 × Fin 2 | A p.1 p.2 ≠0} : Finset _) = {(1,1)} := by
              ext ⟨i, j⟩
              fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
            rw [hset]; simp
          rw [hsum, hcard]; try omega
      · have h11 : A 1 1 =1 := by
          have h1' : A 1 1 =0 ∨ A 1 1 =1 := by simpa [h01] using hb 0 1
          have h2' : A 1 1 =1 ∨ A 1 1 =2 := by simpa [h10] using hc 1 0
          rcases h1' with (h | h)
          · rcases h2' with (h' | h')
            · rw [h] at h'; omega
            · rw [h] at h'; omega
          · rcases h2' with (h' | h')
            · rw [h] at h'; omega
            · exact h
        subst hS; subst hN
        have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j) =2 := by
          simp [h00, h01, h10, h11]
        have hcard : (#{p : Fin 2 × Fin 2 | A p.1 p.2 ≠0}) =2 := by
          have hset : ({p : Fin 2 × Fin 2 | A p.1 p.2 ≠0} : Finset _) = {(1,0), (1,1)} := by
            ext ⟨i, j⟩
            fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
          rw [hset]; simp
        rw [hsum, hcard]; try omega
    · rcases h10_cases with (h10 | h10)
      · have h11 : A 1 1 =1 := by
          have h1' : A 1 1 =1 ∨ A 1 1 =2 := by simpa [h01] using hb 0 1
          have h2' : A 1 1 =0 ∨ A 1 1 =1 := by simpa [h10] using hc 1 0
          rcases h1' with (h | h)
          · rcases h2' with (h' | h')
            · rw [h] at h'; omega
            · exact h
          · rcases h2' with (h' | h')
            · rw [h] at h'; omega
            · rw [h] at h'; omega
        subst hS; subst hN
        have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j) =2 := by
          simp [h00, h01, h10, h11]
        have hcard : (#{p : Fin 2 × Fin 2 | A p.1 p.2 ≠0}) =2 := by
          have hset : ({p : Fin 2 × Fin 2 | A p.1 p.2 ≠0} : Finset _) = {(0,1), (1,1)} := by
            ext ⟨i, j⟩
            fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
          rw [hset]; simp
        rw [hsum, hcard]; try omega
      · have h11_cases : A 1 1 =1 ∨ A 1 1 =2 := by
          simpa [h01] using hb 0 1
        rcases h11_cases with (h11 | h11)
        · subst hS; subst hN
          have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j) =3 := by
            simp [h00, h01, h10, h11]
          have hcard : (#{p : Fin 2 × Fin 2 | A p.1 p.2 ≠0}) =3 := by
            have hset : ({p : Fin 2 × Fin 2 | A p.1 p.2 ≠0} : Finset _) = {(0,1), (1,0), (1,1)} := by
              ext ⟨i, j⟩
              fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
            rw [hset]; simp
          rw [hsum, hcard]; try omega
        · subst hS; subst hN
          have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j) =4 := by
            simp [h00, h01, h10, h11]
          have hcard : (#{ p : Fin 2 × Fin 2 | A p.1 p.2 ≠0}) =3 := by
            have hset : ({p : Fin 2 × Fin 2 | A p.1 p.2 ≠0} : Finset _) = {(0,1), (1,0), (1,1)} := by
              ext ⟨i, j⟩
              fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
            rw [hset]; simp
          rw [hsum, hcard]; try omega
  | succ m ih =>
    intro S hS N hN

    have h_diag_01 : ∀ (i j : Fin (m+3)), (i : ℕ) + (j : ℕ) = m+2 → A i j =0 ∨ A i j =1 := by
      intro i j hsum
      by_cases hi0 : i ≠0
      · let i' : Fin (m+2) := Fin.pred i hi0
        have hi_eq : Fin.succ i' = i := Fin.succ_pred i hi0
        have hzero : A (Fin.castSucc i') j =0 := by
          have hsum' : (Fin.castSucc i' : ℕ) + (j : ℕ) ≤ m+1 := by
            have h_cast : (Fin.castSucc i' : ℕ) = (i' : ℕ) := by simp
            have h_succ_val : (Fin.succ i' : ℕ) = (i' : ℕ) +1 := by simp
            have hi_val : (Fin.succ i' : ℕ) = (i : ℕ) := by rw [hi_eq]
            rw [h_cast]
            have hi_val' : (i : ℕ) = (i' : ℕ) +1 := by
              rw [← hi_val, h_succ_val]
            omega
          exact ha (Fin.castSucc i') j hsum'
        have hb' := hb i' j
        rw [hi_eq] at hb'
        rcases hb' with (h | h)
        · left; rw [h, hzero]
        · right; rw [h, hzero]
      · have hi_eq0 : i =0 := by
          by_contra h; exact hi0 h
        have hj0 : j ≠0 := by
          intro hzeroj
          have hsumzero : (i : ℕ) + (j : ℕ) =0 := by simp [hi_eq0, hzeroj]
          rw [hsum] at hsumzero
          omega
        let j' : Fin (m+2) := Fin.pred j hj0
        have hj_eq : Fin.succ j' = j := Fin.succ_pred j hj0
        have hzero : A i (Fin.castSucc j') =0 := by
          have hsum' : (i : ℕ) + (Fin.castSucc j' : ℕ) ≤ m+1 := by
            have h_cast : (Fin.castSucc j' : ℕ) = (j' : ℕ) := by simp
            have h_succ_val : (Fin.succ j' : ℕ) = (j' : ℕ) +1 := by simp
            have hj_val : (Fin.succ j' : ℕ) = (j : ℕ) := by rw [hj_eq]
            rw [h_cast]
            have hj_val' : (j : ℕ) = (j' : ℕ) +1 := by
              rw [← hj_val, h_succ_val]
            omega
          exact ha i (Fin.castSucc j') hsum'
        have hc' := hc i j'
        rw [hj_eq] at hc'
        rcases hc' with (h | h)
        · left; rw [h, hzero]
        · right; rw [h, hzero]
    by_cases h_all_zero : ∀ (i j : Fin (m+3)), (i : ℕ) + (j : ℕ) = m+2 → A i j =0
    ·
      have h_first_row : ∀ (j : Fin (m+3)), A 0 j =0 := by
        intro j
        by_cases hsum : (0 : ℕ) + (j : ℕ) ≤ m+1
        · exact ha 0 j hsum
        · have hsum_eq : (0 : ℕ) + (j : ℕ) = m+2 := by omega
          exact h_all_zero 0 j hsum_eq
      have h_first_col : ∀ (i : Fin (m+3)), A i 0 =0 := by
        intro i
        by_cases hsum : (i : ℕ) + (0 : ℕ) ≤ m+1
        · exact ha i 0 hsum
        · have hsum_eq : (i : ℕ) + (0 : ℕ) = m+2 := by omega
          exact h_all_zero i 0 hsum_eq
      let A' : Matrix (Fin (m+2)) (Fin (m+2)) ℕ :=
        fun i j => A (Fin.succ i) (Fin.succ j)
      have ha' : ∀ (i j : Fin (m+2)), (i : ℕ) + (j : ℕ) ≤ m → A' i j =0 := by
        intro i j hsum
        dsimp [A']
        by_cases hsum_lt : (i : ℕ) + (j : ℕ) < m
        · have hsum' : ((Fin.succ i : ℕ) + (Fin.succ j : ℕ) : ℕ) ≤ m+1 := by
            simp; omega
          exact ha (Fin.succ i) (Fin.succ j) hsum'
        · have hsum_eq : (i : ℕ) + (j : ℕ) = m := by omega
          have hsum_diag : ((Fin.succ i : ℕ) + (Fin.succ j : ℕ) : ℕ) = m+2 := by
            simp; omega
          exact h_all_zero (Fin.succ i) (Fin.succ j) hsum_diag
      have hb' : ∀ (i : Fin (m+1)) (j : Fin (m+2)),
          A' (Fin.succ i) j = A' (Fin.castSucc i) j ∨
          A' (Fin.succ i) j = A' (Fin.castSucc i) j +1 := by
        intro i j
        have h := hb (Fin.succ i) (Fin.succ j)
        rw [← Fin.succ_castSucc i] at h
        simpa [A'] using h
      have hc' : ∀ (i : Fin (m+2)) (j : Fin (m+1)),
          A' i (Fin.succ j) = A' i (Fin.castSucc j) ∨
          A' i (Fin.succ j) = A' i (Fin.castSucc j) +1 := by
        intro i j
        have h := hc (Fin.succ i) (Fin.succ j)
        rw [← Fin.succ_castSucc j] at h
        simpa [A'] using h

      have h_sum_eq : (∑ i : Fin (m+2), ∑ j : Fin (m+2), A' i j) = (∑ i : Fin (m+3), ∑ j : Fin (m+3), A i j) := by
        dsimp [A']
        have h_rhs : (∑ i : Fin (m+3), ∑ j : Fin (m+3), A i j) = (∑ i : Fin (m+2), ∑ j : Fin (m+2), A (Fin.succ i) (Fin.succ j)) := by
          rw [Fin.sum_univ_succ (f := λ i => ∑ j : Fin (m+3), A i j)]
          have h0 : (∑ j : Fin (m+3), A 0 j) =0 := by simp [h_first_row]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl (λ i hi => ?_)
          rw [Fin.sum_univ_succ (f := λ j => A (Fin.succ i) j)]
          have h1 : A (Fin.succ i) 0 =0 := h_first_col (Fin.succ i)
          rw [h1, zero_add]
        rw [h_rhs]
      have h_card_eq : (#{ p : Fin (m+2) × Fin (m+2) | A' p.1 p.2 ≠0}) = (#{p : Fin (m+3) × Fin (m+3) | A p.1 p.2 ≠0}) := by
        dsimp [A']
        rw [Finset.card_filter, Finset.card_filter]
        rw [← Finset.univ_product_univ, Finset.sum_product, ← Finset.univ_product_univ, Finset.sum_product]
        have h_rhs : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0)) =
                     (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) ≠0 then 1 else 0)) := by
          rw [Fin.sum_univ_succ (f := λ i => ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0))]
          have h0 : (∑ j : Fin (m+3), (if A 0 j ≠0 then 1 else 0)) =0 := by simp [h_first_row]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl (λ i hi => ?_)
          rw [Fin.sum_univ_succ (f := λ j => (if A (Fin.succ i) j ≠0 then 1 else 0))]
          have h1 : (if A (Fin.succ i) 0 ≠0 then 1 else 0) =0 := by simp [h_first_col]
          rw [h1, zero_add]
        simpa using h_rhs.symm

      let S' := ∑ i : Fin (m+2), ∑ j : Fin (m+2), A' i j
      let N' := #{p : Fin (m+2) × Fin (m+2) | A' p.1 p.2 ≠0}
      have h_ih' := ih A' ha' hb' hc' S' rfl N' rfl

      have hS_eq : S = S' := by
        rw [hS, ← h_sum_eq]
      have hN_eq : N = N' := by
        rw [hN, ← h_card_eq]
      rw [← hS_eq, ← hN_eq] at h_ih'

      have h_mul : (m+4 : ℕ) * N ≤ (m+5 : ℕ) * N := Nat.mul_le_mul_right N (by omega)
      exact le_trans h_ih' h_mul
    ·
      have h_exists_one : ∃ (i j : Fin (m+3)), (i : ℕ) + (j : ℕ) = m+2 ∧ A i j =1 := by
        push_neg at h_all_zero
        rcases h_all_zero with ⟨i, j, hsum, h_ne_zero⟩
        have h_cases := h_diag_01 i j hsum
        rcases h_cases with (h0 | h1)
        · exfalso; exact h_ne_zero h0
        · exact ⟨i, j, hsum, h1⟩
      rcases h_exists_one with ⟨i0, j0, hsum_i0j0, hA_i0j0⟩

      let A' : Matrix (Fin (m+2)) (Fin (m+2)) ℕ :=
        fun i j => A (Fin.succ i) (Fin.succ j) -1
      have ha' : ∀ (i j : Fin (m+2)), (i : ℕ) + (j : ℕ) ≤ m → A' i j =0 := by
        intro i j hsum
        dsimp [A']
        by_cases hsum_lt : (i : ℕ) + (j : ℕ) < m
        · have hsum' : ((Fin.succ i : ℕ) + (Fin.succ j : ℕ) : ℕ) ≤ m+1 := by
            simp; omega
          have hzero := ha (Fin.succ i) (Fin.succ j) hsum'
          simp [hzero]
        · have hsum_eq : (i : ℕ) + (j : ℕ) = m := by omega
          have hsum_diag : ((Fin.succ i : ℕ) + (Fin.succ j : ℕ) : ℕ) = m+2 := by
            simp; omega
          have h_cases := h_diag_01 (Fin.succ i) (Fin.succ j) hsum_diag
          rcases h_cases with (h0 | h1)
          · simp [h0]
          · simp [h1]
      have hb' : ∀ (i : Fin (m+1)) (j : Fin (m+2)),
          A' (Fin.succ i) j = A' (Fin.castSucc i) j ∨
          A' (Fin.succ i) j = A' (Fin.castSucc i) j +1 := by
        intro i j
        have h := hb (Fin.succ i) (Fin.succ j)
        rcases h with (h_eq | h_add)
        · left; dsimp [A']; rw [h_eq, Fin.succ_castSucc i]
        · dsimp [A']; rw [Fin.succ_castSucc i, h_add]; omega
      have hc' : ∀ (i : Fin (m+2)) (j : Fin (m+1)),
          A' i (Fin.succ j) = A' i (Fin.castSucc j) ∨
          A' i (Fin.succ j) = A' i (Fin.castSucc j) +1 := by
        intro i j
        have h := hc (Fin.succ i) (Fin.succ j)
        rcases h with (h_eq | h_add)
        · left; dsimp [A']; rw [h_eq, Fin.succ_castSucc j]
        · dsimp [A']; rw [Fin.succ_castSucc j, h_add]; omega

      let S' := ∑ i : Fin (m+2), ∑ j : Fin (m+2), A' i j
      let N' := #{p : Fin (m+2) × Fin (m+2) | A' p.1 p.2 ≠0}
      let r := #{p : Fin (m+3) × Fin (m+3) | A p.1 p.2 =1}

      have h_top_row : ∀ (j : Fin (m+3)), A 0 j =0 ∨ A 0 j =1 := by
        intro j
        by_cases hsum : (0 : ℕ) + (j : ℕ) ≤ m+1
        · left; exact ha 0 j hsum
        · have hsum_eq : (0 : ℕ) + (j : ℕ) = m+2 := by omega
          exact h_diag_01 0 j hsum_eq
      have h_left_col : ∀ (i : Fin (m+3)), A i 0 =0 ∨ A i 0 =1 := by
        intro i
        by_cases hsum : (i : ℕ) + (0 : ℕ) ≤ m+1
        · left; exact ha i 0 hsum
        · have hsum_eq : (i : ℕ) + (0 : ℕ) = m+2 := by omega
          exact h_diag_01 i 0 hsum_eq
      have h_top_row_sub : ∀ j : Fin (m+3), A 0 j -1 =0 := by
        intro j
        rcases h_top_row j with (h | h)
        · simp [h]
        · simp [h]
      have h_left_col_sub : ∀ i : Fin (m+3), A i 0 -1 =0 := by
        intro i
        rcases h_left_col i with (h | h)
        · simp [h]
        · simp [h]
      have h_sum_eq : S = N + S' := by
        rw [hS, hN]
        dsimp [S']
        have hN_eq : (#{p : Fin (m+3) × Fin (m+3) | A p.1 p.2 ≠0}) = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0)) := by
          rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
        rw [hN_eq]
        exact calc
          (∑ i : Fin (m+3), ∑ j : Fin (m+3), A i j) = (∑ i : Fin (m+3), ∑ j : Fin (m+3), ((if A i j ≠0 then 1 else 0) + (A i j -1))) := by
            refine Finset.sum_congr rfl (λ i hi => Finset.sum_congr rfl (λ j hj => ?_))
            exact add_sub_one_eq (A i j)
          _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0)) + (∑ i : Fin (m+3), ∑ j : Fin (m+3), (A i j -1)) := by
            simp [Finset.sum_add_distrib]
          _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0)) + (∑ i : Fin (m+2), ∑ j : Fin (m+2), (A (Fin.succ i) (Fin.succ j) -1)) := by
            have h_sum_submatrix : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (A i j -1)) = (∑ i : Fin (m+2), ∑ j : Fin (m+2), (A (Fin.succ i) (Fin.succ j) -1)) := by
              calc
                (∑ i : Fin (m+3), ∑ j : Fin (m+3), (A i j -1)) = (∑ j : Fin (m+3), (A 0 j -1)) + (∑ i : Fin (m+2), ∑ j : Fin (m+3), (A (Fin.succ i) j -1)) := by
                  rw [Fin.sum_univ_succ (f := λ i => ∑ j : Fin (m+3), (A i j -1))]
                _ =0 + (∑ i : Fin (m+2), ∑ j : Fin (m+3), (A (Fin.succ i) j -1)) := by
                  simp [h_top_row_sub]
                _ = (∑ i : Fin (m+2), ∑ j : Fin (m+3), (A (Fin.succ i) j -1)) := by simp
                _ = (∑ i : Fin (m+2), ((A (Fin.succ i) 0 -1) + (∑ j : Fin (m+2), (A (Fin.succ i) (Fin.succ j) -1)))) := by
                  refine Finset.sum_congr rfl (λ i hi => ?_)
                  rw [Fin.sum_univ_succ (f := λ j => A (Fin.succ i) j -1)]
                _ = (∑ i : Fin (m+2), (0 + (∑ j : Fin (m+2), (A (Fin.succ i) (Fin.succ j) -1)))) := by
                  refine Finset.sum_congr rfl (λ i hi => ?_)
                  rw [h_left_col_sub (Fin.succ i)]
                _ = (∑ i : Fin (m+2), ∑ j : Fin (m+2), (A (Fin.succ i) (Fin.succ j) -1)) := by simp
            rw [h_sum_submatrix]
          _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0)) + (∑ i : Fin (m+2), ∑ j : Fin (m+2), A' i j) := by rfl
      have h_card_eq : N = N' + r := by
        rw [hN]
        dsimp [N', r]

        rw [show (#{p : Fin (m+3) × Fin (m+3) | A p.1 p.2 ≠0}) =
                 (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0)) from by
          rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]]
        rw [show (#{ p : Fin (m+2) × Fin (m+2) | A' p.1 p.2 ≠0}) =
                 (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A' i j ≠0 then 1 else 0)) from by
          rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]]
        rw [show (#{ p : Fin (m+3) × Fin (m+3) | A p.1 p.2 =1}) =
                 (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) from by
          rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]]

        calc
          (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≠0 then 1 else 0))
              = (∑ i : Fin (m+3), ∑ j : Fin (m+3), ((if A i j =1 then 1 else 0) + (if A i j -1 ≠0 then 1 else 0))) := by
                refine Finset.sum_congr rfl (λ i hi => Finset.sum_congr rfl (λ j hj => ?_))
                rw [indicator_split (A i j)]
          _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) +
              (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j -1 ≠0 then 1 else 0)) := by
                simp [Finset.sum_add_distrib]
          _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) +
              (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) -1 ≠0 then 1 else 0)) := by

                have h_sum_submatrix : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j -1 ≠0 then 1 else 0)) =
                    (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) -1 ≠0 then 1 else 0)) := by
                  calc
                    (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j -1 ≠0 then 1 else 0))
                        = (∑ j : Fin (m+3), (if A 0 j -1 ≠0 then 1 else 0)) +
                          (∑ i : Fin (m+2), ∑ j : Fin (m+3), (if A (Fin.succ i) j -1 ≠0 then 1 else 0)) := by
                      rw [Fin.sum_univ_succ (f := λ i => ∑ j : Fin (m+3), (if A i j -1 ≠0 then 1 else 0))]
                    _ = 0 + (∑ i : Fin (m+2), ∑ j : Fin (m+3), (if A (Fin.succ i) j -1 ≠0 then 1 else 0)) := by
                      simp [h_top_row_sub]
                    _ = (∑ i : Fin (m+2), ∑ j : Fin (m+3), (if A (Fin.succ i) j -1 ≠0 then 1 else 0)) := by simp
                    _ = (∑ i : Fin (m+2), ((if A (Fin.succ i) 0 -1 ≠0 then 1 else 0) +
                          (∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) -1 ≠0 then 1 else 0)))) := by
                      refine Finset.sum_congr rfl (λ i hi => ?_)
                      rw [Fin.sum_univ_succ (f := λ j => (if A (Fin.succ i) j -1 ≠0 then 1 else 0))]
                    _ = (∑ i : Fin (m+2), (0 + (∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) -1 ≠0 then 1 else 0)))) := by
                      refine Finset.sum_congr rfl (λ i hi => ?_)
                      rw [h_left_col_sub (Fin.succ i)]
                      simp
                    _ = (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) -1 ≠0 then 1 else 0)) := by
                      simp
                rw [h_sum_submatrix]
          _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) +
              (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A' i j ≠0 then 1 else 0)) := by
                simp [A']
          _ = (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A' i j ≠0 then 1 else 0)) +
              (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) := by rw [add_comm]

      have h_ih' := ih A' ha' hb' hc' S' rfl N' rfl

      have h_exists_one_above (i j : Fin (m+3)) (hi : A i j ≥2) : ∃ i' : Fin (m+3), (i' : ℕ) < (i : ℕ) ∧ A i' j =1 := by
        let S : Finset (Fin (m+3)) := Finset.filter (λ k => A k j ≥2) Finset.univ
        have hSnonempty : S.Nonempty := ⟨i, by simp [S, hi]⟩
        let i_min := S.min' hSnonempty
        have hi_min_mem : i_min ∈ S := Finset.min'_mem _ hSnonempty
        have hi_min_ge2 : A i_min j ≥2 := (Finset.mem_filter.mp hi_min_mem).2
        have hi_min_le_i : (i_min : ℕ) ≤ (i : ℕ) := by
          have hi_mem : i ∈ S := by simp [S, hi]
          have hle := Finset.min'_le S i hi_mem
          exact Fin.le_iff_val_le_val.mp hle
        by_cases hi_min_ne_zero : i_min ≠0
        · let i_pred : Fin (m+2) := Fin.pred i_min hi_min_ne_zero
          have h_succ_pred : Fin.succ i_pred = i_min := Fin.succ_pred i_min hi_min_ne_zero
          have hi_pred_cast_notin_S : Fin.castSucc i_pred ∉ S := by
            intro hcast
            have hle := Finset.min'_le S (Fin.castSucc i_pred) hcast
            have hval_lt : (Fin.castSucc i_pred : ℕ) < (i_min : ℕ) := by
              rw [← h_succ_pred]
              simp
            have hval_le : (i_min : ℕ) ≤ (Fin.castSucc i_pred : ℕ) := Fin.le_iff_val_le_val.mp hle
            omega
          have hi_pred_cast_lt_two : A (Fin.castSucc i_pred) j <2 := by
            simp [S] at hi_pred_cast_notin_S
            omega
          have h_cases := hb i_pred j
          rw [h_succ_pred] at h_cases
          rcases h_cases with (h_eq | h_add)
          · rw [h_eq] at hi_min_ge2
            omega
          · rw [h_add] at hi_min_ge2
            have h_ge_one : A (Fin.castSucc i_pred) j ≥1 := by omega
            have h_lt_two : A (Fin.castSucc i_pred) j <2 := hi_pred_cast_lt_two
            have h_eq_one : A (Fin.castSucc i_pred) j =1 := by omega
            have h_lt : (Fin.castSucc i_pred : ℕ) < (i_min : ℕ) := by
              rw [← h_succ_pred]; simp
            have h_lt_i : (Fin.castSucc i_pred : ℕ) < (i : ℕ) := by omega
            exact ⟨Fin.castSucc i_pred, h_lt_i, h_eq_one⟩
        · have hi_min_eq0 : i_min =0 := by
            by_contra h; exact hi_min_ne_zero h
          rw [hi_min_eq0] at hi_min_ge2
          have hleft := h_top_row j
          rcases hleft with (h0 | h1)
          · omega
          · omega
      have h_exists_one_left (i : Fin (m+3)) (h_ex : ∃ j, A i j ≥2) : ∃ j', A i j' =1 := by
        rcases h_ex with ⟨j, hi⟩
        let S : Finset (Fin (m+3)) := Finset.filter (λ k => A i k ≥2) Finset.univ
        have hSnonempty : S.Nonempty := ⟨j, by simp [S, hi]⟩
        have hj_min : A i (S.min' hSnonempty) ≥2 := (Finset.mem_filter.mp (Finset.min'_mem _ hSnonempty)).2
        set j_min := S.min' hSnonempty with hj_min_def
        have hj_min_val : A i j_min ≥2 := hj_min
        by_cases hj_min_ne_zero : j_min ≠0
        · let j_pred : Fin (m+2) := Fin.pred j_min hj_min_ne_zero
          have h_succ_pred : Fin.succ j_pred = j_min := Fin.succ_pred j_min hj_min_ne_zero
          have hj_pred_cast_notin_S : Fin.castSucc j_pred ∉ S := by
            intro hcast
            have hle := Finset.min'_le S (Fin.castSucc j_pred) hcast
            have hval_lt : (Fin.castSucc j_pred : ℕ) < (j_min : ℕ) := by
              rw [← h_succ_pred]
              simp
            have hval_le : (j_min : ℕ) ≤ (Fin.castSucc j_pred : ℕ) := Fin.le_iff_val_le_val.mp hle
            omega
          have hj_pred_cast_lt_two : A i (Fin.castSucc j_pred) <2 := by
            simp [S] at hj_pred_cast_notin_S
            omega
          have h_cases := hc i j_pred
          rw [h_succ_pred] at h_cases
          rcases h_cases with (h_eq | h_add)
          · rw [h_eq] at hj_min_val
            omega
          · rw [h_add] at hj_min_val
            have h_ge_one : A i (Fin.castSucc j_pred) ≥1 := by omega
            have h_lt_two : A i (Fin.castSucc j_pred) <2 := hj_pred_cast_lt_two
            have h_eq_one : A i (Fin.castSucc j_pred) =1 := by omega
            exact ⟨Fin.castSucc j_pred, h_eq_one⟩
        · have hj_min_eq0 : j_min =0 := by
            by_contra h; exact hj_min_ne_zero h
          rw [hj_min_eq0] at hj_min_val
          have hright := h_left_col i
          rcases hright with (h0 | h1)
          · omega
          · omega
      have h_N'_r : 2 * N' ≤ (m+2) * r := by

        have hN'_sum : N' = (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) ≥2 then 1 else 0)) := by
          dsimp [N']
          rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
          refine Finset.sum_congr rfl (λ i hi => Finset.sum_congr rfl (λ j hj => ?_))
          have h_eq : ∀ a : ℕ, (a -1 ≠0) ↔ a ≥2 := by
            intro a; omega
          simp [A', h_eq]
        have hr_sum : r = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) := by
          dsimp [r]
          rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]

        have h_sum_extend : (∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A (Fin.succ i) (Fin.succ j) ≥2 then 1 else 0)) =
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) := by
          rw [Fin.sum_univ_succ (f := λ i => ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0))]
          have h0 : (∑ j : Fin (m+3), (if A 0 j ≥2 then 1 else 0)) =0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rcases h_top_row j with (h | h)
            · simp [h]
            · simp [h]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl (λ i hi => ?_)
          rw [Fin.sum_univ_succ (f := λ j => (if A (Fin.succ i) j ≥2 then 1 else 0))]
          have h1 : (if A (Fin.succ i) 0 ≥2 then 1 else 0) =0 := by
            rcases h_left_col (Fin.succ i) with (h | h)
            · simp [h]
            · simp [h]
          rw [h1, zero_add]

        have h_col_ineq (j : Fin (m+3)) :
            (∑ i : Fin (m+3), (if A i j ≥2 then 1 else 0)) ≤
            (∑ i : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) := by
          let Tj := Finset.filter (λ i => A i j =1) Finset.univ
          by_cases hTj_empty : Tj.Nonempty
          · let i_min := Tj.min' hTj_empty
            have hi_min_mem : i_min ∈ Tj := Finset.min'_mem _ hTj_empty
            have hi_min_one : A i_min j =1 := (Finset.mem_filter.mp hi_min_mem).2
            have h_gt : ∀ i, A i j ≥2 → (i_min : ℕ) < (i : ℕ) := by
              intro i hi_ge2
              by_contra! hle
              have h_one_below := h_exists_one_above i j hi_ge2
              rcases h_one_below with ⟨i', hi'_lt_i, hi'_one⟩
              have hi'_mem_Tj : i' ∈ Tj := by
                simp [Tj, hi'_one]
              have hi'_lt_i_min : (i' : ℕ) < (i_min : ℕ) := by omega
              have hle' := Finset.min'_le Tj i' hi'_mem_Tj
              have hval_le : (i_min : ℕ) ≤ (i' : ℕ) := Fin.le_iff_val_le_val.mp hle'
              omega
            have hLHS_eq : (∑ i : Fin (m+3), (if A i j ≥2 then 1 else 0)) =
                (Finset.filter (λ i => A i j ≥2) Finset.univ).card := by
              rw [Finset.card_filter]
            have hRHS_ge : (m+2 - (i_min : ℕ)) ≤ (∑ i : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) := by
              have hsum : (∑ i : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) =
                  ∑ i ∈ Tj, (m+2 - (i : ℕ)) := by
                simp [Tj, Finset.sum_filter]
              rw [hsum]
              have h_nonneg : ∀ i ∈ Tj, 0 ≤ (m+2 - (i : ℕ)) := by
                intro i hi; omega
              have h_single : (m+2 - (i_min : ℕ)) = ∑ i ∈ ({i_min} : Finset (Fin (m+3))), (m+2 - (i : ℕ)) := by simp
              rw [h_single]
              apply Finset.sum_le_sum_of_subset
              intro x hx
              have hx_eq : x = i_min := Finset.mem_singleton.mp hx
              rw [hx_eq]
              exact hi_min_mem
            have h_card_Sj : (Finset.filter (λ i => A i j ≥2) Finset.univ).card ≤ (m+2 - (i_min : ℕ)) := by
              let Sj := Finset.filter (λ i => A i j ≥2) Finset.univ
              have hSj_subset : Sj ⊆ Finset.filter (λ i : Fin (m+3) => (i_min : ℕ) < (i : ℕ)) (Finset.univ : Finset (Fin (m+3))) := by
                intro i hi
                have hi_ge2 : A i j ≥2 := by
                  simpa [Sj, Finset.mem_filter] using hi
                have h_lt := h_gt i hi_ge2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_lt⟩
              have h_card_gt : (Finset.filter (λ i : Fin (m+3) => (i_min : ℕ) < (i : ℕ)) (Finset.univ : Finset (Fin (m+3)))).card = m+2 - (i_min : ℕ) :=
                card_gt i_min
              have h_le_card := Finset.card_le_card hSj_subset
              rw [h_card_gt] at h_le_card
              exact h_le_card
            rw [hLHS_eq]
            exact le_trans h_card_Sj hRHS_ge
          ·
            have h_no_ge2 : ∀ i, ¬ (A i j ≥2) := by
              intro i; by_contra h
              have h_one := h_exists_one_above i j h
              rcases h_one with ⟨i', hi'_lt_i, hi'⟩
              have hi'_mem : i' ∈ Tj := by simp [Tj, hi']
              exact hTj_empty ⟨i', hi'_mem⟩
            have h_sum_zero : (∑ i : Fin (m+3), (if A i j ≥2 then 1 else 0)) =0 := by
              apply Finset.sum_eq_zero
              intro i hi
              have h := h_no_ge2 i
              simp [h]
            rw [h_sum_zero]
            apply Nat.zero_le

        have h_row_ineq (i : Fin (m+3)) :
            (∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) ≤
            (∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0)) := by

          have h_exists_one_left_strict (i j : Fin (m+3)) (hi : A i j ≥2) : ∃ j' : Fin (m+3), (j' : ℕ) < (j : ℕ) ∧ A i j' =1 := by
            let S : Finset (Fin (m+3)) := Finset.filter (λ k => A i k ≥2) Finset.univ
            have hSnonempty : S.Nonempty := ⟨j, by simp [S, hi]⟩
            let j_min := S.min' hSnonempty
            have hj_min_mem : j_min ∈ S := Finset.min'_mem _ hSnonempty
            have hj_min_ge2 : A i j_min ≥2 := (Finset.mem_filter.mp hj_min_mem).2
            have hj_min_le_j : (j_min : ℕ) ≤ (j : ℕ) := by
              have hj_mem : j ∈ S := by simp [S, hi]
              have hle := Finset.min'_le S j hj_mem
              exact Fin.le_iff_val_le_val.mp hle
            by_cases hj_min_ne_zero : j_min ≠0
            · let j_pred : Fin (m+2) := Fin.pred j_min hj_min_ne_zero
              have h_succ_pred : Fin.succ j_pred = j_min := Fin.succ_pred j_min hj_min_ne_zero
              have hj_pred_cast_notin_S : Fin.castSucc j_pred ∉ S := by
                intro hcast
                have hle := Finset.min'_le S (Fin.castSucc j_pred) hcast
                have hval_lt : (Fin.castSucc j_pred : ℕ) < (j_min : ℕ) := by
                  rw [← h_succ_pred]; simp
                have hval_le : (j_min : ℕ) ≤ (Fin.castSucc j_pred : ℕ) := Fin.le_iff_val_le_val.mp hle
                omega
              have hj_pred_cast_lt_two : A i (Fin.castSucc j_pred) <2 := by
                simp [S] at hj_pred_cast_notin_S; omega
              have h_cases := hc i j_pred
              rw [h_succ_pred] at h_cases
              rcases h_cases with (h_eq | h_add)
              · rw [h_eq] at hj_min_ge2; omega
              · rw [h_add] at hj_min_ge2
                have h_ge_one : A i (Fin.castSucc j_pred) ≥1 := by omega
                have h_lt_two : A i (Fin.castSucc j_pred) <2 := hj_pred_cast_lt_two
                have h_eq_one : A i (Fin.castSucc j_pred) =1 := by omega
                have h_lt : (Fin.castSucc j_pred : ℕ) < (j_min : ℕ) := by
                  rw [← h_succ_pred]; simp
                have h_lt_j : (Fin.castSucc j_pred : ℕ) < (j : ℕ) := by omega
                exact ⟨Fin.castSucc j_pred, h_lt_j, h_eq_one⟩
            · have hj_min_eq0 : j_min =0 := by
                by_contra h; exact hj_min_ne_zero h
              rw [hj_min_eq0] at hj_min_ge2
              have hright := h_left_col i
              rcases hright with (h0 | h1)
              · omega
              · omega
          let Ti := Finset.filter (λ j => A i j =1) Finset.univ
          by_cases hTi_empty : Ti.Nonempty
          · let j_min := Ti.min' hTi_empty
            have hj_min_mem : j_min ∈ Ti := Finset.min'_mem _ hTi_empty
            have hj_min_one : A i j_min =1 := (Finset.mem_filter.mp hj_min_mem).2
            have h_gt : ∀ j, A i j ≥2 → (j_min : ℕ) < (j : ℕ) := by
              intro j hj_ge2
              by_contra! hle
              have h_one_right := h_exists_one_left_strict i j hj_ge2
              rcases h_one_right with ⟨j', hj'_lt_j, hj'_one⟩
              have hj'_mem_Ti : j' ∈ Ti := by
                simp [Ti, hj'_one]
              have hj'_lt_j_min : (j' : ℕ) < (j_min : ℕ) := by omega
              have hle' := Finset.min'_le Ti j' hj'_mem_Ti
              have hval_le : (j_min : ℕ) ≤ (j' : ℕ) := Fin.le_iff_val_le_val.mp hle'
              omega
            have hLHS_eq : (∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) =
                (Finset.filter (λ j => A i j ≥2) Finset.univ).card := by
              rw [Finset.card_filter]
            have hRHS_ge : (m+2 - (j_min : ℕ)) ≤ (∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0)) := by
              have hsum : (∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0)) =
                  ∑ j ∈ Ti, (m+2 - (j : ℕ)) := by
                simp [Ti, Finset.sum_filter]
              rw [hsum]
              have h_nonneg : ∀ j ∈ Ti, 0 ≤ (m+2 - (j : ℕ)) := by
                intro j hj; omega
              have h_single : (m+2 - (j_min : ℕ)) = ∑ j ∈ ({j_min} : Finset (Fin (m+3))), (m+2 - (j : ℕ)) := by simp
              rw [h_single]
              apply Finset.sum_le_sum_of_subset
              intro x hx
              have hx_eq : x = j_min := Finset.mem_singleton.mp hx
              rw [hx_eq]
              exact hj_min_mem
            have h_card_Sj : (Finset.filter (λ j => A i j ≥2) Finset.univ).card ≤ (m+2 - (j_min : ℕ)) := by
              let Sj := Finset.filter (λ j => A i j ≥2) Finset.univ
              have hSj_subset : Sj ⊆ Finset.filter (λ j : Fin (m+3) => (j_min : ℕ) < (j : ℕ)) (Finset.univ : Finset (Fin (m+3))) := by
                intro j hj
                have hj_ge2 : A i j ≥2 := by
                  simpa [Sj, Finset.mem_filter] using hj
                have h_lt := h_gt j hj_ge2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_lt⟩
              have h_card_gt : (Finset.filter (λ j : Fin (m+3) => (j_min : ℕ) < (j : ℕ)) (Finset.univ : Finset (Fin (m+3)))).card = m+2 - (j_min : ℕ) :=
                card_gt j_min
              have h_le_card := Finset.card_le_card hSj_subset
              rw [h_card_gt] at h_le_card
              exact h_le_card
            rw [hLHS_eq]
            exact le_trans h_card_Sj hRHS_ge
          ·
            have h_no_ge2 : ∀ j, ¬ (A i j ≥2) := by
              intro j; by_contra h
              have h_one := h_exists_one_left_strict i j h
              rcases h_one with ⟨j', hj'_lt_j, hj'⟩
              have hj'_mem : j' ∈ Ti := by simp [Ti, hj']
              exact hTi_empty ⟨j', hj'_mem⟩
            have h_sum_zero : (∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) =0 := by
              apply Finset.sum_eq_zero
              intro j hj
              have h := h_no_ge2 j
              simp [h]
            rw [h_sum_zero]
            apply Nat.zero_le

        have h_sum_col : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) ≤
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) := by
          calc
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0))
                = (∑ j : Fin (m+3), ∑ i : Fin (m+3), (if A i j ≥2 then 1 else 0)) := by rw [Finset.sum_comm]
            _ ≤ (∑ j : Fin (m+3), ∑ i : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) :=
                Finset.sum_le_sum (λ j hj => h_col_ineq j)
            _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) := by rw [Finset.sum_comm]
        have h_sum_row : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) ≤
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0)) := by
          refine Finset.sum_le_sum (λ i hi => ?_)
          exact h_row_ineq i

        have h_add_unmerged : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) + (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) ≤
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) + (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0)) :=
          add_le_add h_sum_col h_sum_row
        have h_RHS_combine : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) +
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0)) =
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then ((m+2 - (i : ℕ)) + (m+2 - (j : ℕ))) else 0)) := by
          calc
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) +
                (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0))
                = ∑ i : Fin (m+3), ((∑ j : Fin (m+3), (if A i j =1 then (m+2 - (i : ℕ)) else 0)) + (∑ j : Fin (m+3), (if A i j =1 then (m+2 - (j : ℕ)) else 0))) := by
              rw [← Finset.sum_add_distrib]
            _ = ∑ i : Fin (m+3), ∑ j : Fin (m+3), ((if A i j =1 then (m+2 - (i : ℕ)) else 0) + (if A i j =1 then (m+2 - (j : ℕ)) else 0)) := by
              refine Finset.sum_congr rfl (λ i hi => ?_)
              rw [Finset.sum_add_distrib]
            _ = (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then ((m+2 - (i : ℕ)) + (m+2 - (j : ℕ))) else 0)) := by
              refine Finset.sum_congr rfl (λ i hi => Finset.sum_congr rfl (λ j hj => ?_))
              by_cases h : A i j =1
              · simp [h]
              · simp [h]
        have h_add : 2 * (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) ≤
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then ((m+2 - (i : ℕ)) + (m+2 - (j : ℕ))) else 0)) := by
          have h_temp : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) + (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j ≥2 then 1 else 0)) ≤
              (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then ((m+2 - (i : ℕ)) + (m+2 - (j : ℕ))) else 0)) :=
            h_add_unmerged.trans h_RHS_combine.le
          rw [two_mul]
          exact h_temp

        have h_bound : (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then ((m+2 - (i : ℕ)) + (m+2 - (j : ℕ))) else 0)) ≤
            (m+2) * (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) := by
          have h_pointwise : ∀ i j, (if A i j =1 then ((m+2 - (i : ℕ)) + (m+2 - (j : ℕ))) else 0) ≤ (m+2) * (if A i j =1 then 1 else 0) := by
            intro i j
            by_cases h_one : A i j =1
            · have h_ij : (i : ℕ) + (j : ℕ) ≥ m+2 := by
                by_contra! hle
                have hle' : (i : ℕ) + (j : ℕ) ≤ m+1 := by omega
                have hzero := ha i j hle'
                rw [hzero] at h_one
                omega
              have h_term : (m+2 - (i : ℕ)) + (m+2 - (j : ℕ)) ≤ m+2 := by
                omega
              simp [h_one, h_term]
            · simp [h_one]
          calc
            (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then ((m+2 - (i : ℕ)) + (m+2 - (j : ℕ))) else 0))
                ≤ (∑ i : Fin (m+3), ∑ j : Fin (m+3), (m+2) * (if A i j =1 then 1 else 0)) :=
              Finset.sum_le_sum (λ i hi => Finset.sum_le_sum (λ j hj => h_pointwise i j))
            _ = (m+2) * (∑ i : Fin (m+3), ∑ j : Fin (m+3), (if A i j =1 then 1 else 0)) := by
              simp_rw [← Finset.mul_sum]

        rw [← h_sum_extend] at h_add
        rw [← hN'_sum] at h_add
        have h_final : 2 * N' ≤ (m+2) * r := by
          apply le_trans h_add
          rw [hr_sum]
          exact h_bound
        exact h_final

      have h_double : 2 * N ≤ (m+4) * r := by
        rw [h_card_eq]
        calc
          2 * (N' + r) = 2*N' + 2*r := by ring
          _ ≤ (m+2)*r + 2*r := Nat.add_le_add h_N'_r (le_refl _)
          _ = (m+4)*r := by ring

      rw [h_sum_eq, h_card_eq]
      have h1 : 3 * S' ≤ (m+4) * N' := h_ih'
      have h2 : 2 * (N' + r) ≤ (m+4) * r := by
        rw [h_card_eq] at h_double
        exact h_double
      have h2' : 2 * N' ≤ (m+2) * r := by
        have h2_ex : 2*N' + 2*r ≤ (m+4)*r := by
          simpa [Nat.mul_add] using h2
        have h_eq : (m+4)*r = (m+2)*r + 2*r := by ring
        rw [h_eq] at h2_ex
        exact (Nat.add_le_add_iff_right (n := 2*r)).mp h2_ex
      have h_main : (m+7)*N' + 3*r ≤ (m+5)*N' + (m+5)*r := by
        have h_goal : (m+5)*N' + (2*N' + 3*r) ≤ (m+5)*N' + ((m+2)*r + 3*r) :=
          Nat.add_le_add_left (Nat.add_le_add_right h2' (3*r)) ((m+5)*N')
        calc
          (m+7)*N' + 3*r = (m+5)*N' + (2*N' + 3*r) := by ring
          _ ≤ (m+5)*N' + ((m+2)*r + 3*r) := h_goal
          _ = (m+5)*N' + (m+5)*r := by ring
      have h_target : 3 * ((N' + r) + S') ≤ (m+5) * (N' + r) := by
        calc
          3 * ((N' + r) + S') = 3*(N' + r) + 3*S' := by ring
          _ ≤ 3*(N' + r) + (m+4)*N' := Nat.add_le_add_left h1 _
          _ = 3*N' + 3*r + (m+4)*N' := by ring
          _ = (m+7)*N' + 3*r := by ring
          _ ≤ (m+5)*N' + (m+5)*r := h_main
          _ = (m+5)*(N' + r) := by ring
      exact h_target