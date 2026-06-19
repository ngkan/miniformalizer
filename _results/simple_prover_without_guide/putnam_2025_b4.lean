import Mathlib

open BigOperators Finset Matrix

set_option maxHeartbeats 400000

lemma sum_diff_telescope (N : ℕ) (x : ℕ → ℤ) : (∑ k ∈ Finset.Icc (1 : ℕ) N, (x k - x (k+1))) = x 1 - x (N+1) := by
  induction' N with N IH
  · simp
  · have hpos : (1 : ℕ) ≤ N+1 := by omega
    have h := Finset.sum_Icc_succ_top hpos (λ k => (x k - x (k+1)))
    rw [h]
    rw [IH]
    ring

lemma telescoping_sum (n : ℕ) (x : ℕ → ℤ) : (∑ k ∈ Finset.Icc (1 : ℕ) (n+1), (((n+2 : ℤ) - (↑k : ℤ)) * (x k - x (k+1)))) = ((n+2 : ℤ) * x 1) - (∑ k ∈ Finset.Icc (1 : ℕ) (n+2 : ℕ), x k) := by
  induction' n with n IH
  · simp [Finset.Icc_ofNat_ofNat]; ring
  · set N := n+1 with hN
    have hN_pos : (1 : ℕ) ≤ N+1 := by omega
    let f (k : ℕ) : ℤ := ((N+2 : ℤ) - (↑k : ℤ)) * (x k - x (k+1))
    let g (k : ℕ) : ℤ := ((N+1 : ℤ) - (↑k : ℤ)) * (x k - x (k+1))
    let d (k : ℕ) : ℤ := x k - x (k+1)
    have h_split : (∑ k ∈ Finset.Icc (1 : ℕ) (N+1), f k) = (∑ k ∈ Finset.Icc (1 : ℕ) N, f k) + f (N+1) := by
      rw [Finset.sum_Icc_succ_top hN_pos f]
    rw [h_split]
    have h_fN1 : f (N+1) = (x (N+1) - x (N+2)) := by
      dsimp [f]
      have h_coeff : ((N+2 : ℤ) - ((N : ℤ)+1)) = 1 := by omega
      rw [h_coeff]
      simp
    rw [h_fN1]
    have h_sum_rel : (∑ k ∈ Finset.Icc (1 : ℕ) N, f k) = (∑ k ∈ Finset.Icc (1 : ℕ) N, g k) + (∑ k ∈ Finset.Icc (1 : ℕ) N, d k) := by
      have h_eq_sum : (∑ k ∈ Finset.Icc (1 : ℕ) N, f k) = (∑ k ∈ Finset.Icc (1 : ℕ) N, (g k + d k)) := by
        refine Finset.sum_congr rfl (λ k hk => ?_)
        dsimp [f, g, d]
        have h_coeff : ((N+2 : ℤ) - (↑k : ℤ)) = ((N+1 : ℤ) - (↑k : ℤ)) + 1 := by omega
        rw [h_coeff]
        ring
      rw [h_eq_sum, Finset.sum_add_distrib]
    rw [h_sum_rel]
    rw [sum_diff_telescope N x]
    ring_nf
    rw [hN]
    have h_g_sum : (∑ k ∈ Finset.Icc (1 : ℕ) (n+1), g k) = (∑ k ∈ Finset.Icc (1 : ℕ) (n+1), (((n+2 : ℤ) - (↑k : ℤ)) * (x k - x (k+1)))) := by
      dsimp [g]
      rw [hN]
      refine Finset.sum_congr rfl (λ k hk => ?_)
      push_cast
      ring
    rw [h_g_sum]
    rw [IH]

    have h_index1 : (2 : ℕ) + (n+1) = n+3 := by omega
    have h_index2 : (n+1)+2 = n+3 := by omega
    rw [h_index1, h_index2]
    have h_sum_split_R : (∑ k ∈ Finset.Icc (1 : ℕ) (n+3), x k) = (∑ k ∈ Finset.Icc (1 : ℕ) (n+2), x k) + x (n+3) := by
      rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ (n+2)+1) (λ k => x k)]
    rw [h_sum_split_R]
    rw [Nat.cast_add, Nat.cast_one]
    ring

theorem putnam_2025_b4
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (S : ℕ)
    (hS : S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j)
    (N : ℕ)
    (hN : N = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}) :
    3 * S ≤ (m + 4) * N := by
  let n := m + 2

  let M : Matrix (Fin n) (Fin n) ℕ := fun i j => ((i : ℕ) + (j : ℕ) - m)

  have hA_le_M : ∀ (i j : Fin n), A i j ≤ M i j := by
    let P (s : ℕ) : Prop := ∀ (i j : Fin n), ((i : ℕ) + (j : ℕ) = s) → A i j ≤ M i j
    have hP : ∀ s, (∀ t < s, P t) → P s := by
      intro s IH i j hs
      by_cases hle : (i : ℕ) + (j : ℕ) ≤ m
      · rw [ha i j hle]
        exact Nat.zero_le (M i j)
      · have hm_lt : m < (i : ℕ) + (j : ℕ) := by omega
        by_cases hi0 : i = 0
        · subst hi0
          have hj0 : j ≠ 0 := by
            intro h; subst h; simp at hm_lt
          rcases (Fin.exists_succ_eq.mpr hj0) with ⟨j', hj⟩
          subst hj
          rcases hc 0 j' with (h | h)
          · rw [h]
            have hsum : ((0 : Fin n) : ℕ) + ((Fin.castSucc j' : Fin n) : ℕ) < s := by
              rw [← hs]; simp
            have hle' := IH _ hsum (0 : Fin n) (Fin.castSucc j') rfl
            refine le_trans hle' ?_
            unfold M
            have h1 : ((0 : Fin n) : ℕ) + ((Fin.castSucc j' : Fin n) : ℕ) = (j' : ℕ) := by simp
            have h2 : ((0 : Fin n) : ℕ) + ((Fin.succ j' : Fin n) : ℕ) = (j' : ℕ) + 1 := by simp
            rw [h1, h2]
            have hle_sum : (j' : ℕ) ≤ (j' : ℕ) + 1 := by omega
            exact Nat.sub_le_sub_right hle_sum m
          · rw [h]
            have hsum : ((0 : Fin n) : ℕ) + ((Fin.castSucc j' : Fin n) : ℕ) < s := by
              rw [← hs]; simp
            have hle' := IH _ hsum (0 : Fin n) (Fin.castSucc j') rfl
            have h1 : A 0 (Fin.castSucc j') + 1 ≤ M 0 (Fin.castSucc j') + 1 :=
              add_le_add_left hle' 1
            have h2 : M 0 (Fin.castSucc j') + 1 ≤ M 0 (Fin.succ j') := by
              unfold M
              have hc1 : ((0 : Fin n) : ℕ) + ((Fin.castSucc j' : Fin n) : ℕ) = (j' : ℕ) := by simp
              have hc2 : ((0 : Fin n) : ℕ) + ((Fin.succ j' : Fin n) : ℕ) = (j' : ℕ) + 1 := by simp
              rw [hc1, hc2]
              have hj'_ge_m : m ≤ (j' : ℕ) := by
                omega
              omega
            exact le_trans h1 h2
        · rcases (Fin.exists_succ_eq.mpr hi0) with ⟨i', hi⟩
          subst hi
          rcases hb i' j with (h | h)
          · rw [h]
            have hsum : ((Fin.castSucc i' : Fin n) : ℕ) + (j : ℕ) < s := by
              rw [← hs]; simp
            have hle' := IH _ hsum (Fin.castSucc i') j rfl
            refine le_trans hle' ?_
            unfold M
            have h1 : ((Fin.castSucc i' : Fin n) : ℕ) + (j : ℕ) = (i' : ℕ) + (j : ℕ) := by simp
            have h2 : ((Fin.succ i' : Fin n) : ℕ) + (j : ℕ) = (i' : ℕ) + 1 + (j : ℕ) := by simp
            rw [h1, h2]
            have hle_sum : (i' : ℕ) + (j : ℕ) ≤ (i' : ℕ) + 1 + (j : ℕ) := by omega
            exact Nat.sub_le_sub_right hle_sum m
          · rw [h]
            have hsum : ((Fin.castSucc i' : Fin n) : ℕ) + (j : ℕ) < s := by
              rw [← hs]; simp
            have hle' := IH _ hsum (Fin.castSucc i') j rfl
            have h1 : A (Fin.castSucc i') j + 1 ≤ M (Fin.castSucc i') j + 1 :=
              add_le_add_left hle' 1
            have h2 : M (Fin.castSucc i') j + 1 ≤ M (Fin.succ i') j := by
              unfold M
              have hc1 : ((Fin.castSucc i' : Fin n) : ℕ) + (j : ℕ) = (i' : ℕ) + (j : ℕ) := by simp
              have hc2 : ((Fin.succ i' : Fin n) : ℕ) + (j : ℕ) = (i' : ℕ) + 1 + (j : ℕ) := by simp
              rw [hc1, hc2]
              have hi'_j_ge_m : m ≤ (i' : ℕ) + (j : ℕ) := by
                omega
              omega
            exact le_trans h1 h2
    have h_all_s : ∀ s, P s := by
      intro s; refine Nat.strong_induction_on s ?_
      exact hP
    intro i j
    apply h_all_s ((i : ℕ) + (j : ℕ)) i j rfl

  have h_mono_row (i : Fin n) : Monotone (A i) := by
    rw [Fin.monotone_iff_le_succ]
    intro j
    rcases hc i j with (h | h)
    · rw [h]
    · rw [h]
      exact Nat.le_succ _
  have h_mono_col (j : Fin n) : Monotone (λ i : Fin n => A i j) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    rcases hb i j with (h | h)
    · rw [h]
    · rw [h]
      exact Nat.le_succ _

  have h_boundary_left : ∀ (i : Fin n), A i 0 ≤ 1 := by
    intro i
    have h := hA_le_M i 0
    unfold M at h
    simp at h
    have hi_val : (i : ℕ) ≤ m+1 := by
      have := i.2; omega
    have hsub : (i : ℕ) - m ≤ 1 := by omega
    exact le_trans h hsub
  have h_boundary_up : ∀ (j : Fin n), A 0 j ≤ 1 := by
    intro j
    have h := hA_le_M 0 j
    unfold M at h
    simp at h
    have hj_val : (j : ℕ) ≤ m+1 := by
      have := j.2; omega
    have hsub : (j : ℕ) - m ≤ 1 := by omega
    exact le_trans h hsub

  have exists_value_left (i : Fin n) (j : Fin n) (k : ℕ) (hk : 1 ≤ k) (hA : A i j ≥ k+1) : ∃ j' : Fin n, (j' : ℕ) ≤ (j : ℕ) ∧ A i j' = k := by
    induction' j using Fin.induction with j IH
    ·
      have hA0 := h_boundary_left i
      omega
    ·
      rcases hc i j with (h_eq | h_eq)
      · rw [h_eq] at hA
        rcases IH hA with ⟨j', hj'_le, hj'_val⟩
        refine ⟨j', le_trans hj'_le (Fin.castSucc_le_succ j), hj'_val⟩
      · rw [h_eq] at hA
        have hA' : A i (Fin.castSucc j) ≥ k := by omega
        by_cases hk_eq : A i (Fin.castSucc j) = k
        · refine ⟨Fin.castSucc j, Fin.castSucc_le_succ j, hk_eq⟩
        · have h_ge : A i (Fin.castSucc j) ≥ k+1 := by omega
          rcases IH h_ge with ⟨j', hj'_le, hj'_val⟩
          refine ⟨j', le_trans hj'_le (Fin.castSucc_le_succ j), hj'_val⟩
  have exists_value_up (i : Fin n) (j : Fin n) (k : ℕ) (hk : 1 ≤ k) (hA : A i j ≥ k+1) : ∃ i' : Fin n, (i' : ℕ) ≤ (i : ℕ) ∧ A i' j = k := by
    induction' i using Fin.induction with i IH
    ·
      have hA0 := h_boundary_up j
      omega
    ·
      rcases hb i j with (h_eq | h_eq)
      · rw [h_eq] at hA
        rcases IH hA with ⟨i', hi'_le, hi'_val⟩
        refine ⟨i', le_trans hi'_le (Fin.castSucc_le_succ i), hi'_val⟩
      · rw [h_eq] at hA
        have hA' : A (Fin.castSucc i) j ≥ k := by omega
        by_cases hk_eq : A (Fin.castSucc i) j = k
        · refine ⟨Fin.castSucc i, Fin.castSucc_le_succ i, hk_eq⟩
        · have h_ge : A (Fin.castSucc i) j ≥ k+1 := by omega
          rcases IH h_ge with ⟨i', hi'_le, hi'_val⟩
          refine ⟨i', le_trans hi'_le (Fin.castSucc_le_succ i), hi'_val⟩

  let Nk (k : ℕ) : ℕ := Finset.card (Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k) Finset.univ)
  have hNk1 : Nk 1 = N := by
    dsimp [Nk]
    rw [hN]
    congr
    ext p; omega

  have h_recurrence (k : ℕ) (hk : 1 ≤ k) (hk_bound : k ≤ m+1) : (m+4 - k) * Nk (k+1) ≤ (m+2 - k) * Nk k := by
    set Lk1 := Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ
    set Ek := Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 = k) Finset.univ

    have h_Nk_eq : Nk k = (Lk1.card : ℕ) + (Ek.card : ℕ) := by
      dsimp [Nk, Lk1, Ek]

      classical
      have h_disjoint : Disjoint (Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ)
          (Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 = k) Finset.univ) := by
        apply Finset.disjoint_filter.mpr
        intro p hp hpA
        omega
      have h_union : (Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k) Finset.univ) =
          (Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ) ∪
          (Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 = k) Finset.univ) := by
        ext p; simp; omega
      rw [h_union, Finset.card_union_of_disjoint h_disjoint]

    have h_double : 2 * (Lk1.card : ℕ) ≤ (m+2 - k) * (Ek.card : ℕ) := by

      have h_row_sum : (Lk1.card : ℕ) ≤ ∑ q ∈ Ek, (n - 1 - (q.2 : ℕ)) := by

        classical
        have h_card_eq : (Lk1.card : ℕ) = ∑ i : Fin n, (Finset.filter (λ j : Fin n => A i j ≥ k+1) Finset.univ).card := by
          dsimp [Lk1]
          have h_maps_to : Set.MapsTo (λ p : Fin n × Fin n => p.1) ((Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ) : Set (Fin n × Fin n)) ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
            intro p hp; exact Finset.mem_univ _
          rw [Finset.card_eq_sum_card_fiberwise h_maps_to]
          refine Finset.sum_congr rfl (λ i hi => ?_)
          have h_fiber_eq : ({a ∈ Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ | a.1 = i} : Finset (Fin n × Fin n)).card = (Finset.filter (λ j : Fin n => A i j ≥ k+1) Finset.univ).card := by
            have h_inj : Function.Injective (λ j : Fin n => (i, j)) := by
              intro j1 j2 h; exact (Prod.mk.inj h).2
            have h_eq : ({a ∈ Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ | a.1 = i} : Finset (Fin n × Fin n)) = (Finset.filter (λ j : Fin n => A i j ≥ k+1) Finset.univ).image (λ j => (i, j)) := by
              ext ⟨x, y⟩; constructor
              · intro h
                rcases Finset.mem_filter.mp h with ⟨h_filter, hx⟩
                rcases Finset.mem_filter.mp h_filter with ⟨h_mem, hA⟩
                subst hx
                apply Finset.mem_image.mpr
                refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩
              · intro h
                rcases Finset.mem_image.mp h with ⟨j, hj, h_eq⟩
                have h1 : i = x := (Prod.mk.inj h_eq).1
                have h2 : j = y := (Prod.mk.inj h_eq).2
                subst h1; subst h2
                rcases Finset.mem_filter.mp hj with ⟨_, hA⟩
                refine Finset.mem_filter.mpr ⟨?_, rfl⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
            rw [h_eq, Finset.card_image_of_injective _ h_inj]
          rw [h_fiber_eq]
        rw [h_card_eq]
        have h_sum_row_eq : (∑ q ∈ Ek, (n - 1 - (q.2 : ℕ))) = (∑ i : Fin n, ∑ j ∈ Finset.filter (λ j : Fin n => A i j = k) Finset.univ, (n - 1 - (j : ℕ))) := by
          classical
          calc
            (∑ q ∈ Ek, (n - 1 - (q.2 : ℕ))) = ∑ i : Fin n, ∑ q ∈ (Finset.filter (λ q : Fin n × Fin n => q.1 = i) Ek), (n - 1 - (q.2 : ℕ)) := by
              rw [Finset.sum_fiberwise (g := λ q : Fin n × Fin n => q.1)]
            _ = ∑ i : Fin n, ∑ j ∈ Finset.filter (λ j : Fin n => A i j = k) Finset.univ, (n - 1 - (j : ℕ)) := by
              refine Finset.sum_congr rfl (λ i hi => ?_)
              have h_fiber_eq : (Finset.filter (λ q : Fin n × Fin n => q.1 = i) Ek) =
                  (Finset.filter (λ j : Fin n => A i j = k) Finset.univ).image (λ j => (i, j)) := by
                ext q; constructor
                · intro hq
                  rcases Finset.mem_filter.mp hq with ⟨hqEk, hq_eq⟩
                  have hq_val : A q.1 q.2 = k := (Finset.mem_filter.mp hqEk).2
                  rw [hq_eq] at hq_val
                  refine Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_val⟩, ?_⟩
                  exact Prod.ext hq_eq.symm rfl
                · intro hq
                  rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
                  rcases Finset.mem_filter.mp hj with ⟨_, hj_val⟩
                  refine Finset.mem_filter.mpr ⟨?_, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_val⟩
              have h_inj : Set.InjOn (λ (j : Fin n) => (i, j)) (Finset.filter (λ j : Fin n => A i j = k) Finset.univ) := by
                intro j1 hj1 j2 hj2 h
                exact (Prod.mk.inj h).2
              rw [h_fiber_eq]
              simpa using (Finset.sum_image (f := λ (j : Fin n) => (i, j)) (g := λ q => (n - 1 - (q.2 : ℕ))) h_inj)
        rw [h_sum_row_eq]
        refine Finset.sum_le_sum (λ i hi => ?_)

        by_cases h_empty : (Finset.filter (λ j : Fin n => A i j = k) Finset.univ).Nonempty
        · set j_max := (Finset.filter (λ j : Fin n => A i j = k) Finset.univ).max' h_empty with hj_max_def
          have hj_max_mem : j_max ∈ Finset.filter (λ j : Fin n => A i j = k) Finset.univ :=
            Finset.max'_mem _ h_empty
          have h_val : A i j_max = k := (Finset.mem_filter.mp hj_max_mem).2

          have h_gt : ∀ j : Fin n, A i j ≥ k+1 → (j_max : ℕ) < (j : ℕ) := by
            intro j hA_j
            by_contra! hle

            have hle_val : (j : ℕ) ≤ (j_max : ℕ) := by omega
            have hle_fin : j ≤ j_max := by
              rw [Fin.le_iff_val_le_val]
              exact hle_val
            have hA_ineq : A i j ≤ A i j_max := (h_mono_row i) hle_fin
            rw [h_val] at hA_ineq
            omega

          have h_card_le : (Finset.filter (λ j : Fin n => A i j ≥ k+1) Finset.univ).card ≤ n - 1 - (j_max : ℕ) := by

            have h_subset : (Finset.filter (λ j : Fin n => A i j ≥ k+1) Finset.univ) ⊆
                (Finset.filter (λ j : Fin n => (j_max : ℕ) < (j : ℕ)) Finset.univ) := by
              intro j hj
              rcases Finset.mem_filter.mp hj with ⟨_, hA_j⟩
              apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ _, h_gt j hA_j⟩
            have h_card_subset : (Finset.filter (λ j : Fin n => A i j ≥ k+1) Finset.univ).card ≤
                (Finset.filter (λ j : Fin n => (j_max : ℕ) < (j : ℕ)) Finset.univ).card :=
              Finset.card_le_card h_subset

            have h_card_gt : (Finset.filter (λ j : Fin n => (j_max : ℕ) < (j : ℕ)) Finset.univ).card = n - 1 - (j_max : ℕ) := by

              have h_eq : (Finset.filter (λ j : Fin n => (j_max : ℕ) < (j : ℕ)) Finset.univ) = Finset.Ioi j_max := by
                ext j; simp [Finset.mem_Ioi]
              rw [h_eq]
              rw [Fin.card_Ioi]

            omega

          have h_sum_ge : n - 1 - (j_max : ℕ) ≤ ∑ j ∈ Finset.filter (λ j : Fin n => A i j = k) Finset.univ, (n - 1 - (j : ℕ)) := by
            have h_mem : j_max ∈ Finset.filter (λ j : Fin n => A i j = k) Finset.univ := hj_max_mem
            have h_subset_single : ({j_max} : Finset (Fin n)) ⊆ Finset.filter (λ j : Fin n => A i j = k) Finset.univ := by
              intro j hj; simp at hj; subst hj; exact hj_max_mem
            calc
              n - 1 - (j_max : ℕ) = ∑ j ∈ ({j_max} : Finset (Fin n)), (n - 1 - (j : ℕ)) := by simp
              _ ≤ ∑ j ∈ Finset.filter (λ j : Fin n => A i j = k) Finset.univ, (n - 1 - (j : ℕ)) :=
                Finset.sum_le_sum_of_subset h_subset_single

          exact le_trans h_card_le h_sum_ge
        ·
          have h_empty' : Finset.filter (λ j : Fin n => A i j ≥ k+1) Finset.univ = ∅ := by
            apply Finset.not_nonempty_iff_eq_empty.mp
            intro hne
            rcases hne with ⟨j, hj⟩
            rcases Finset.mem_filter.mp hj with ⟨_, hA_j⟩
            rcases exists_value_left i j k hk hA_j with ⟨j', hj'_le, hj'_val⟩
            apply h_empty
            exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_val⟩⟩
          rw [h_empty']; exact Nat.zero_le _

      have h_col_sum : (Lk1.card : ℕ) ≤ ∑ q ∈ Ek, (n - 1 - (q.1 : ℕ)) := by

        classical
        have h_card_eq : (Lk1.card : ℕ) = ∑ j : Fin n, (Finset.filter (λ i : Fin n => A i j ≥ k+1) Finset.univ).card := by
          dsimp [Lk1]
          have h_maps_to : Set.MapsTo (λ p : Fin n × Fin n => p.2) ((Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ) : Set (Fin n × Fin n)) ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
            intro p hp; exact Finset.mem_univ _
          rw [Finset.card_eq_sum_card_fiberwise h_maps_to]
          refine Finset.sum_congr rfl (λ j hj => ?_)
          have h_fiber_eq : ({a ∈ Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ | a.2 = j} : Finset (Fin n × Fin n)).card = (Finset.filter (λ i : Fin n => A i j ≥ k+1) Finset.univ).card := by
            have h_inj : Function.Injective (λ i : Fin n => (i, j)) := by
              intro i1 i2 h; exact (Prod.mk.inj h).1
            have h_eq : ({a ∈ Finset.filter (λ p : Fin n × Fin n => A p.1 p.2 ≥ k+1) Finset.univ | a.2 = j} : Finset (Fin n × Fin n)) = (Finset.filter (λ i : Fin n => A i j ≥ k+1) Finset.univ).image (λ i => (i, j)) := by
              ext ⟨x, y⟩; constructor
              · intro h
                rcases Finset.mem_filter.mp h with ⟨h_filter, hy⟩
                rcases Finset.mem_filter.mp h_filter with ⟨h_mem, hA⟩
                subst hy
                apply Finset.mem_image.mpr
                refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩
              · intro h
                rcases Finset.mem_image.mp h with ⟨i, hi, h_eq⟩
                have h1 : i = x := (Prod.mk.inj h_eq).1
                have h2 : j = y := (Prod.mk.inj h_eq).2
                subst h1; subst h2
                rcases Finset.mem_filter.mp hi with ⟨_, hA⟩
                refine Finset.mem_filter.mpr ⟨?_, rfl⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
            rw [h_eq, Finset.card_image_of_injective _ h_inj]
          rw [h_fiber_eq]
        rw [h_card_eq]
        have h_sum_col_eq : (∑ q ∈ Ek, (n - 1 - (q.1 : ℕ))) = (∑ j : Fin n, ∑ i ∈ Finset.filter (λ i : Fin n => A i j = k) Finset.univ, (n - 1 - (i : ℕ))) := by
          classical
          calc
            (∑ q ∈ Ek, (n - 1 - (q.1 : ℕ))) = ∑ j : Fin n, ∑ q ∈ (Finset.filter (λ q : Fin n × Fin n => q.2 = j) Ek), (n - 1 - (q.1 : ℕ)) := by
              rw [Finset.sum_fiberwise (g := λ q : Fin n × Fin n => q.2)]
            _ = ∑ j : Fin n, ∑ i ∈ Finset.filter (λ i : Fin n => A i j = k) Finset.univ, (n - 1 - (i : ℕ)) := by
              refine Finset.sum_congr rfl (λ j hj => ?_)
              have h_fiber_eq : (Finset.filter (λ q : Fin n × Fin n => q.2 = j) Ek) =
                  (Finset.filter (λ i : Fin n => A i j = k) Finset.univ).image (λ i => (i, j)) := by
                ext q; constructor
                · intro hq
                  rcases Finset.mem_filter.mp hq with ⟨hqEk, hq_eq⟩
                  have hq_val : A q.1 q.2 = k := (Finset.mem_filter.mp hqEk).2
                  rw [hq_eq] at hq_val
                  refine Finset.mem_image.mpr ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_val⟩, ?_⟩
                  exact Prod.ext rfl hq_eq.symm
                · intro hq
                  rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
                  rcases Finset.mem_filter.mp hi with ⟨_, hi_val⟩
                  refine Finset.mem_filter.mpr ⟨?_, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_val⟩
              have h_inj : Set.InjOn (λ (i : Fin n) => (i, j)) (Finset.filter (λ i : Fin n => A i j = k) Finset.univ) := by
                intro i1 hi1 i2 hi2 h
                exact (Prod.mk.inj h).1
              rw [h_fiber_eq]
              simpa using (Finset.sum_image (f := λ (i : Fin n) => (i, j)) (g := λ q => (n - 1 - (q.1 : ℕ))) h_inj)
        rw [h_sum_col_eq]
        refine Finset.sum_le_sum (λ j hj => ?_)
        by_cases h_empty : (Finset.filter (λ i : Fin n => A i j = k) Finset.univ).Nonempty
        · set i_max := (Finset.filter (λ i : Fin n => A i j = k) Finset.univ).max' h_empty with hi_max_def
          have hi_max_mem : i_max ∈ Finset.filter (λ i : Fin n => A i j = k) Finset.univ :=
            Finset.max'_mem _ h_empty
          have h_val : A i_max j = k := (Finset.mem_filter.mp hi_max_mem).2
          have h_gt : ∀ i : Fin n, A i j ≥ k+1 → (i_max : ℕ) < (i : ℕ) := by
            intro i hA_i
            by_contra! hle
            have hle_val : (i : ℕ) ≤ (i_max : ℕ) := by omega
            have hle_fin : i ≤ i_max := by
              rw [Fin.le_iff_val_le_val]
              exact hle_val
            have hA_ineq : A i j ≤ A i_max j := (h_mono_col j) hle_fin
            rw [h_val] at hA_ineq
            omega
          have h_card_le : (Finset.filter (λ i : Fin n => A i j ≥ k+1) Finset.univ).card ≤ n - 1 - (i_max : ℕ) := by
            have h_subset : (Finset.filter (λ i : Fin n => A i j ≥ k+1) Finset.univ) ⊆
                (Finset.filter (λ i : Fin n => (i_max : ℕ) < (i : ℕ)) Finset.univ) := by
              intro i hi
              rcases Finset.mem_filter.mp hi with ⟨_, hA_i⟩
              apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ _, h_gt i hA_i⟩
            have h_card_subset : (Finset.filter (λ i : Fin n => A i j ≥ k+1) Finset.univ).card ≤
                (Finset.filter (λ i : Fin n => (i_max : ℕ) < (i : ℕ)) Finset.univ).card :=
              Finset.card_le_card h_subset
            have h_eq : (Finset.filter (λ i : Fin n => (i_max : ℕ) < (i : ℕ)) Finset.univ) = Finset.Ioi i_max := by
              ext i; simp [Finset.mem_Ioi]
            have h_card_gt : (Finset.filter (λ i : Fin n => (i_max : ℕ) < (i : ℕ)) Finset.univ).card = n - 1 - (i_max : ℕ) := by
              rw [h_eq, Fin.card_Ioi]
            omega
          have h_sum_ge : n - 1 - (i_max : ℕ) ≤ ∑ i ∈ Finset.filter (λ i : Fin n => A i j = k) Finset.univ, (n - 1 - (i : ℕ)) := by
            have h_mem : i_max ∈ Finset.filter (λ i : Fin n => A i j = k) Finset.univ := hi_max_mem
            have h_subset_single : ({i_max} : Finset (Fin n)) ⊆ Finset.filter (λ i : Fin n => A i j = k) Finset.univ := by
              intro i hi; simp at hi; subst hi; exact hi_max_mem
            calc
              n - 1 - (i_max : ℕ) = ∑ i ∈ ({i_max} : Finset (Fin n)), (n - 1 - (i : ℕ)) := by simp
              _ ≤ ∑ i ∈ Finset.filter (λ i : Fin n => A i j = k) Finset.univ, (n - 1 - (i : ℕ)) :=
                Finset.sum_le_sum_of_subset h_subset_single
          exact le_trans h_card_le h_sum_ge
        · have h_empty' : Finset.filter (λ i : Fin n => A i j ≥ k+1) Finset.univ = ∅ := by
            apply Finset.not_nonempty_iff_eq_empty.mp
            intro hne
            rcases hne with ⟨i, hi⟩
            rcases Finset.mem_filter.mp hi with ⟨_, hA_i⟩
            rcases exists_value_up i j k hk hA_i with ⟨i', hi'_le, hi'_val⟩
            apply h_empty
            exact ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'_val⟩⟩
          rw [h_empty']; exact Nat.zero_le _

      have h_sum : ∑ q ∈ Ek, ((n - 1 - (q.2 : ℕ)) + (n - 1 - (q.1 : ℕ))) ≤ (m + 2 - k) * (Ek.card : ℕ) := by
        have h_term_le : (∑ q ∈ Ek, ((n - 1 - (q.2 : ℕ)) + (n - 1 - (q.1 : ℕ)))) ≤ (∑ q ∈ Ek, (m+2 - k)) :=
          Finset.sum_le_sum (λ q hq => by
            have hq_val : A q.1 q.2 = k := (Finset.mem_filter.mp hq).2
            have hq_ineq : (q.1 : ℕ) + (q.2 : ℕ) ≥ m + k := by
              have hM := hA_le_M q.1 q.2
              unfold M at hM
              rw [hq_val] at hM
              omega
            have h_sum_pair : (n - 1 - (q.2 : ℕ)) + (n - 1 - (q.1 : ℕ)) = 2*n - 2 - ((q.1 : ℕ) + (q.2 : ℕ)) := by
              omega
            rw [h_sum_pair]
            omega)
        have h_sum_const : (∑ q ∈ Ek, (m+2 - k)) = (Ek.card : ℕ) * (m+2 - k) :=
          Finset.sum_const_nat (λ _ _ => rfl)
        rw [h_sum_const, mul_comm] at h_term_le
        exact h_term_le
      calc
        2 * (Lk1.card : ℕ) = (Lk1.card : ℕ) + (Lk1.card : ℕ) := by ring
        _ ≤ (∑ q ∈ Ek, (n - 1 - (q.2 : ℕ))) + (∑ q ∈ Ek, (n - 1 - (q.1 : ℕ))) := add_le_add h_row_sum h_col_sum
        _ = ∑ q ∈ Ek, ((n - 1 - (q.2 : ℕ)) + (n - 1 - (q.1 : ℕ))) := by rw [Finset.sum_add_distrib]
        _ ≤ (m + 2 - k) * (Ek.card : ℕ) := h_sum

    have h_goal : (m+4 - k) * (Lk1.card : ℕ) ≤ (m+2 - k) * ((Lk1.card : ℕ) + (Ek.card : ℕ)) := by
      have h_doubleZ : (2 : ℤ) * (Lk1.card : ℤ) ≤ ((m+2 : ℤ) - (k : ℤ)) * (Ek.card : ℤ) := by
        have h' : (2 : ℤ) * (Lk1.card : ℤ) ≤ ((m+2 - k : ℕ) : ℤ) * (Ek.card : ℤ) := by exact_mod_cast h_double
        have hsub_eq : ((m+2 - k : ℕ) : ℤ) = (m+2 : ℤ) - (k : ℤ) := by
          simp [Nat.cast_sub (by omega : k ≤ m+2), Nat.cast_add]
        rw [hsub_eq] at h'
        exact h'
      have h_goalZ : ((m+4 - k : ℕ) : ℤ) * (Lk1.card : ℤ) ≤ ((m+2 - k : ℕ) : ℤ) * ((Lk1.card : ℤ) + (Ek.card : ℤ)) := by
        have h_left_sub : ((m+4 - k : ℕ) : ℤ) = (m+4 : ℤ) - (k : ℤ) := by
          simp [Nat.cast_sub (by omega : k ≤ m+4), Nat.cast_add]
        have h_right_sub : ((m+2 - k : ℕ) : ℤ) = (m+2 : ℤ) - (k : ℤ) := by
          simp [Nat.cast_sub (by omega : k ≤ m+2), Nat.cast_add]
        rw [h_left_sub, h_right_sub]
        linarith
      exact_mod_cast h_goalZ
    have hNk_succ : Nk (k+1) = Lk1.card := by
      simp [Nk, Lk1]
    have h_target : (m+4 - k) * Nk (k+1) ≤ (m+2 - k) * Nk k := by
      rw [hNk_succ, h_Nk_eq]
      exact h_goal
    exact h_target

  have hS_sum : S = ∑ k ∈ Finset.Icc 1 (m+2), Nk k := by
    rw [hS]

    classical

    have h_max : ∀ p : Fin n × Fin n, A p.1 p.2 ≤ m+2 := by
      intro p
      have h := hA_le_M p.1 p.2
      unfold M at h
      have hp1 : (p.1 : ℕ) ≤ m+1 := by
        have := p.1.2; omega
      have hp2 : (p.2 : ℕ) ≤ m+1 := by
        have := p.2.2; omega
      omega

    have h_single (a : ℕ) (ha : a ≤ m+2) : (∑ k ∈ Finset.Icc 1 a, 1) = (∑ k ∈ Finset.Icc 1 (m+2), if k ≤ a then 1 else 0) := by
      have h_filter : Finset.filter (λ k => k ≤ a) (Finset.Icc 1 (m+2)) = Finset.Icc 1 a := by
        ext k; simp [Finset.mem_Icc]; intro hk h1; exact le_trans hk ha
      calc
        (∑ k ∈ Finset.Icc 1 a, 1) = (Finset.Icc 1 a).card := by simp
        _ = (Finset.filter (λ k => k ≤ a) (Finset.Icc 1 (m+2))).card := by rw [h_filter]
        _ = (∑ k ∈ Finset.Icc 1 (m+2), if k ≤ a then 1 else 0) := by simp
    calc
      (∑ i : Fin n, ∑ j : Fin n, A i j) = (∑ p : Fin n × Fin n, A p.1 p.2) := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, A i j) = (∑ i ∈ (Finset.univ : Finset (Fin n)), ∑ j ∈ (Finset.univ : Finset (Fin n)), A i j) := by simp
          _ = (∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)), A p.1 p.2) := by rw [Finset.sum_product]
          _ = (∑ p : Fin n × Fin n, A p.1 p.2) := by simp [Finset.univ_product_univ]
      _ = (∑ p : Fin n × Fin n, ∑ k ∈ Finset.Icc 1 (A p.1 p.2), 1) := by
        refine Finset.sum_congr rfl (λ p hp => ?_)
        simp
      _ = (∑ p : Fin n × Fin n, ∑ k ∈ Finset.Icc 1 (m+2), if k ≤ A p.1 p.2 then 1 else 0) := by
        refine Finset.sum_congr rfl (λ p hp => ?_)
        have ha : A p.1 p.2 ≤ m+2 := h_max p
        rw [h_single (A p.1 p.2) ha]
      _ = (∑ k ∈ Finset.Icc 1 (m+2), ∑ p : Fin n × Fin n, if k ≤ A p.1 p.2 then 1 else 0) := by
        rw [Finset.sum_comm]
      _ = (∑ k ∈ Finset.Icc 1 (m+2), Nk k) := by
        dsimp [Nk, n]; simp

  let x (k : ℕ) : ℤ := Nk k
  have hx1 : x 1 = (N : ℤ) := by dsimp [x]; rw [hNk1]
  have hx_sum : (S : ℤ) = ∑ k ∈ Finset.Icc (1 : ℕ) (m+2 : ℕ), x k := by
    dsimp [x]
    exact_mod_cast hS_sum

  have h_recZ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m+1) : ((m+4 : ℤ) - (k : ℤ)) * x (k+1) ≤ ((m+2 : ℤ) - (k : ℤ)) * x k := by
    dsimp [x]
    have hk4 : k ≤ m+4 := by omega
    have hk2' : k ≤ m+2 := by omega
    have h_castZ : ((m+4 - k : ℕ) * Nk (k+1) : ℤ) ≤ ((m+2 - k : ℕ) * Nk k : ℤ) := by
      exact_mod_cast h_recurrence k hk1 hk2
    have h_left : ((m+4 : ℤ) - (k : ℤ)) * (Nk (k+1) : ℤ) = ((m+4 - k : ℕ) * Nk (k+1) : ℤ) := by
      simp [Nat.cast_sub hk4]
    have h_right : ((m+2 : ℤ) - (k : ℤ)) * (Nk k : ℤ) = ((m+2 - k : ℕ) * Nk k : ℤ) := by
      simp [Nat.cast_sub hk2']
    rw [h_left, h_right]
    exact h_castZ

  have h_ineq (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m+1) : (2 : ℤ) * x (k+1) ≤ ((m+2 : ℤ) - (k : ℤ)) * (x k - x (k+1)) := by
    have h := h_recZ k hk1 hk2
    have h_sub : ((m+2 : ℤ) - (k : ℤ)) * (x k - x (k+1)) = ((m+2 : ℤ) - (k : ℤ)) * x k - ((m+2 : ℤ) - (k : ℤ)) * x (k+1) := by ring
    rw [h_sub]
    linarith

  have h_ineq_sumZ : (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), ((2 : ℤ) * x (k+1))) ≤
                    (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), (((m+2 : ℤ) - (k : ℤ)) * (x k - x (k+1)))) := by
    refine Finset.sum_le_sum (λ k hk => ?_)
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    have hk1' : 1 ≤ k := by omega
    have hk2' : k ≤ m+1 := by omega
    exact h_ineq k hk1' hk2'

  have h_LHSZ : (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), ((2 : ℤ) * x (k+1))) = (2 : ℤ) * ((∑ k ∈ Finset.Icc (1 : ℕ) (m+2 : ℕ), x k) - x 1) := by
    have h_shift : (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), x (k+1)) = (∑ j ∈ Finset.Icc (2 : ℕ) (m+2 : ℕ), x j) := by
      have h_image : (Finset.Icc (1 : ℕ) (m+1 : ℕ)).image (λ k => k+1) = Finset.Icc (2 : ℕ) (m+2 : ℕ) := by
        ext j; simp
      have h_inj : Set.InjOn (λ (k : ℕ) => k+1) (Finset.Icc (1 : ℕ) (m+1 : ℕ)) := by
        intro a ha b hb h
        exact Nat.succ_inj.mp h
      calc
        (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), x (k+1)) = (∑ j ∈ (Finset.Icc (1 : ℕ) (m+1 : ℕ)).image (λ k => k+1), x j) := by
          rw [Finset.sum_image h_inj]
        _ = (∑ j ∈ Finset.Icc (2 : ℕ) (m+2 : ℕ), x j) := by rw [h_image]
    have h_split : (∑ k ∈ Finset.Icc (1 : ℕ) (m+2 : ℕ), x k) = x 1 + (∑ k ∈ Finset.Icc (2 : ℕ) (m+2 : ℕ), x k) := by
      have h_union : Finset.Icc (1 : ℕ) (m+2 : ℕ) = ({1} : Finset ℕ) ∪ Finset.Icc (2 : ℕ) (m+2 : ℕ) := by
        ext k; simp [Finset.mem_Icc]; omega
      have h_disjoint : Disjoint ({1} : Finset ℕ) (Finset.Icc (2 : ℕ) (m+2 : ℕ)) := by
        simp [Finset.disjoint_singleton_left, Finset.mem_Icc]
      rw [h_union, Finset.sum_union h_disjoint, Finset.sum_singleton]
    calc
      (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), ((2 : ℤ) * x (k+1))) = (2 : ℤ) * (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), x (k+1)) := by
        rw [Finset.mul_sum]
      _ = (2 : ℤ) * (∑ j ∈ Finset.Icc (2 : ℕ) (m+2 : ℕ), x j) := by rw [h_shift]
      _ = (2 : ℤ) * ((∑ k ∈ Finset.Icc (1 : ℕ) (m+2 : ℕ), x k) - x 1) := by
        rw [h_split]; ring

  have h_RHSZ : (∑ k ∈ Finset.Icc (1 : ℕ) (m+1 : ℕ), (((m+2 : ℤ) - (k : ℤ)) * (x k - x (k+1)))) = ((m+2 : ℤ) * x 1) - (∑ k ∈ Finset.Icc (1 : ℕ) (m+2 : ℕ), x k) := by
    rw [telescoping_sum m x]

  rw [h_LHSZ, h_RHSZ] at h_ineq_sumZ
  rw [← hx_sum, hx1] at h_ineq_sumZ

  have h_goalZ : (3 : ℤ) * (S : ℤ) ≤ (m+4 : ℤ) * (N : ℤ) := by nlinarith

  exact_mod_cast h_goalZ