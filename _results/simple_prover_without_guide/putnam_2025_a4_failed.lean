import Mathlib

abbrev putnam_2025_a4_solution : ℕ := 1013

theorem putnam_2025_a4 :
  IsLeast {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1,2024} : Set ℕ))}
  putnam_2025_a4_solution :=
by

  have h_avoid : ∀ (k E : Type*) [DivisionRing k] [Infinite k] [AddCommGroup E] [Module k E]
      (U : Subspace k E) (s : Finset (Subspace k E)),
      (∀ p ∈ s, ¬ (U ≤ p)) → ∃ x ∈ U, ∀ p ∈ s, x ∉ p := by
    intro k E _ _ _ _ U s hs
    let s' : Finset (Subspace k U) := s.image (λ (p : Subspace k E) =>
      (p ⊓ U).comap U.subtype)
    have hs' : (⊤ : Subspace k U) ∉ s' := by
      intro htop
      obtain ⟨p, hp, h_eq⟩ := Finset.mem_image.mp htop
      have hU_sub_p : U ≤ p := by
        intro x hxU
        let xu : U := ⟨x, hxU⟩
        have hx_top : xu ∈ (⊤ : Subspace k U) := Submodule.mem_top
        rw [← h_eq] at hx_top
        have hx_mem : U.subtype xu ∈ p ⊓ U := Submodule.mem_comap.mp hx_top
        have hx_mem' : x ∈ p := by
          have := (Submodule.mem_inf.mp hx_mem).1
          simpa [U.subtype_apply] using this
        exact hx_mem'
      exact hs p hp hU_sub_p
    have huniv : ⋃ p ∈ s', (p : Set U) ≠ Set.univ := Subspace.biUnion_ne_univ_of_top_notMem hs'
    rcases (Set.ne_univ_iff_exists_notMem _).mp huniv with ⟨x, hx⟩
    refine ⟨U.subtype x, Submodule.coe_mem x, λ p hp => ?_⟩
    intro hx_p
    apply hx
    have hp' : (p ⊓ U).comap U.subtype ∈ s' := by
      apply Finset.mem_image.mpr
      exact ⟨p, hp, rfl⟩
    have hx_mem_comap : x ∈ (p ⊓ U).comap U.subtype := by
      have hx_mem_inf : U.subtype x ∈ p ⊓ U := by
        apply Submodule.mem_inf.mpr
        exact ⟨hx_p, Submodule.coe_mem x⟩
      exact Submodule.mem_comap.mpr hx_mem_inf
    refine Set.mem_biUnion hp' hx_mem_comap
  refine ⟨?_, ?_⟩
  ·
    let n : ℕ := 2025
    let k : ℕ := 1013
    let E := EuclideanSpace ℝ (Fin k)

    let adj (i j : Fin n) : Prop := (j.val - i.val = 1) ∨ (j.val - i.val = 2024)

    have h_exists_vecs : ∃ v : Fin n → E,
      (∀ i, v i ≠ 0) ∧
      (∀ i j : Fin n, i < j → (inner ℝ (v i) (v j) = 0 ↔ adj i j)) ∧
      (∀ i j : Fin n, i ≠ j → v i ∉ Submodule.span ℝ {v j}) := by

      have h_induction : ∀ (m : ℕ) (hm : m ≤ n), ∃ v : Fin m → E,
        (∀ i, v i ≠ 0) ∧
        (∀ i j : Fin m, i < j → (inner ℝ (v i) (v j) = 0 ↔ (j.val - i.val = 1))) ∧
        (∀ i j : Fin m, i ≠ j → v i ∉ Submodule.span ℝ {v j}) := by
        intro m hm
        induction' m with m ih
        ·
          refine ⟨λ i => False.elim i.2, ?_, ?_⟩
          · intro i; exact False.elim i.2
          · intro i j hne; exfalso; exact i.2
        ·
          rcases ih (Nat.le_of_lt_succ hm) with ⟨v, hv_nonzero, hv_orth, hv_notpar⟩

          let i0 : Fin (m+1) := ⟨m, by
            have : m < m+1 := Nat.lt_succ_self m
            exact this⟩

          by_cases hm_zero : m = 0
          ·
            subst hm_zero

            let x : E := λ i => if i = 0 then 1 else 0
            have hx_ne_zero : x ≠ 0 := by
              intro h; apply zero_ne_one; exact congrFun (congrArg (λ f => f 0) h) (by simp)

            refine ⟨λ _ => x, ?_, ?_, ?_⟩
            · intro i; exact hx_ne_zero
            · intro i j hij; exact (hij.ne (Fin.ext ?_)).elim
            · intro i j hne; exfalso; apply hne; exact Fin.ext (by
                have : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1

                exact Subsingleton.elim i j)
          ·
            have hm_pos : 1 ≤ m := Nat.one_le_of_lt (Nat.pos_of_ne_zero hm_zero)

            let prev : Fin m := ⟨m-1, by
              have : m-1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_zero) (by omega)
              exact this⟩

            let U : Subspace ℝ E := Submodule.span ℝ {v prev} ⟂

            let s : Finset (Subspace ℝ E) :=
              (Finset.univ.image (λ (j : Fin m) => Submodule.span ℝ {v j} ⟂) ∪
              (Finset.univ.image (λ (j : Fin m) => Submodule.span ℝ {v j}))

            sorry

      rcases h_induction n (le_refl n) with ⟨v, hv_nonzero, hv_orth, hv_notpar⟩

      sorry

    rcases h_exists_vecs with ⟨v, hv_nonzero, hv_orth, hv_notpar⟩
    set A : Fin n → Matrix (Fin k) (Fin k) ℝ := λ i => λ p q => v i p * v i q
    have h_comm : ∀ i j : Fin n, i ≤ j → (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1,2024} : Set ℕ)) := by
      intro i j hij
      by_cases h_eq : i = j
      · subst h_eq; simp [A]
      · have h_lt : i < j := Nat.lt_of_le_of_ne (by exact_mod_cast hij) h_eq
        have h_inner := hv_orth i j h_lt

        sorry
    exact ⟨A, h_comm⟩
  ·
    intro k hk
    rcases hk with ⟨A, hA⟩
    by_contra! hk'
    have hk_lt : k < 1013 := hk'
    have hk_le : k ≤ 1012 := by omega
    sorry