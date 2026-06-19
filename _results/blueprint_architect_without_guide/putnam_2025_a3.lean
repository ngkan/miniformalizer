import Mathlib
import Architect

open Finset Function

@[blueprint (statement :=                                                                                                                                                                                   )]
abbrev putnam_2025_a3_solution : ℕ → Prop := λ _ => False

@[blueprint (statement :=                                                                    )]
def GameString (n : ℕ) := Fin n → Fin 3

@[blueprint (statement :=                                                        )]
def initialState (n : ℕ) : GameString n := fun _ => 0

@[blueprint (statement :=                                                                                                             )]
def isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)

@[blueprint (statement :=                                                                                                                                                               )]
def IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  play.Chain isValidMove (initialState n) ∧
  (initialState n :: play).Nodup

@[blueprint (statement :=                                                                                                                                           )]
inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play

@[blueprint (statement :=                                                                       )]
def AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []

@[blueprint (statement :=                                                                                                                                                                                                                                                                       )]
noncomputable def partner : (n : ℕ) → GameString n → GameString n
| 0, s => s
| n+1, s => λ i =>
    Fin.cases
      (match s ⟨0, Nat.zero_lt_succ _⟩ with
       | (0 : Fin 3) => (0 : Fin 3)
       | 1 => 2
       | 2 => 1)
      (λ i' => partner n (λ j => s (Fin.succ j)) i')
      i

@[blueprint (statement :=                                                   )]
lemma partner_initial (n : ℕ) : partner n (initialState n) = initialState n := by
  induction n with
  | zero =>
    unfold partner initialState; rfl
  | succ n ih =>
    funext i
    unfold partner initialState
    induction i using Fin.induction with
    | zero =>
        simp
    | succ i' hi =>
        simp
        have : (fun j : Fin n => (0 : Fin 3)) = initialState n := rfl
        rw [this, ih]
        rfl

@[blueprint
  (statement :=                                                                )
  (proof :=                                                                                                                                                                               )]
lemma partner_involution (n : ℕ) (s : GameString n) : partner n (partner n s) = s := by
  induction n with
  | zero =>
      simp [partner]
  | succ n ih =>
      apply funext; intro i
      induction i using Fin.induction with
      | zero =>
          simp [partner, Fin.cases_zero]
          have h : ∀ (x : Fin 3),
            (match (match x with | 0 => (0 : Fin 3) | 1 => 2 | 2 => 1) with
             | 0 => (0 : Fin 3) | 1 => 2 | 2 => 1) = x := by
            intro x; fin_cases x <;> rfl
          apply h
      | succ i' ih_i' =>
          simp [partner, Fin.cases_succ, ih]

@[blueprint
  (statement :=                                                                          )
  (proof :=                                                                                                                                                                                 )]
lemma partner_fixed_iff_initial (n : ℕ) (s : GameString n) : partner n s = s ↔ s = initialState n := by
  constructor
  · intro h
    induction n with
    | zero =>
      funext i; exact Fin.elim0 i
    | succ k ih =>
      funext i
      refine Fin.cases ?_ ?_ i
      ·
        have h0 := congrFun h 0
        simp [partner, Fin.cases_zero] at h0
        match hv : s 0 with
        | 0 => rfl
        | 1 =>
          rw [hv] at h0
          have h_match : (match (1 : Fin 3) with |0=>0|1=>2|2=>1) = (2 : Fin 3) := by decide
          have h_neq : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
          rw [h_match] at h0
          exact (h_neq h0).elim
        | 2 =>
          rw [hv] at h0
          have h_match : (match (2 : Fin 3) with |0=>0|1=>2|2=>1) = (1 : Fin 3) := by decide
          have h_neq : (1 : Fin 3) ≠ (2 : Fin 3) := by decide
          rw [h_match] at h0
          exact (h_neq h0).elim
      ·
        intro i'
        have hsucc := congrFun h (Fin.succ i')
        simp [partner, Fin.cases_succ] at hsucc

        have h_tail : partner k (λ j => s (Fin.succ j)) = λ j => s (Fin.succ j) := by
          funext j
          have h_at_j := congrFun h (Fin.succ j)
          simp [partner, Fin.cases_succ] at h_at_j
          exact h_at_j
        have ih_tail := ih (λ j => s (Fin.succ j)) h_tail
        have h_tail_zero : s (Fin.succ i') = 0 := by
          simpa [initialState] using congrFun ih_tail i'
        exact h_tail_zero
  · intro h
    rw [h]
    exact partner_initial n

@[blueprint
  (statement :=                                                                                                                                                                                )
  (proof :=                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         )]
lemma alice_no_winning_strategy_from (n : ℕ) (play : List (GameString n))
    (hvalid : IsValidGamePlay (initialState n :: play))
    (hclosed : ∀ s ∈ (initialState n :: play), partner n s ∈ (initialState n :: play))
    (hturn : play.length % 2 = 0) : ¬ HasWinningStrategy n play := by
  intro h
  exfalso
  unfold IsValidGamePlay at hvalid
  rcases hvalid with ⟨hchain, hnodup⟩
  unfold List.Chain at hchain
  cases hchain
  case cons_cons h1 h2 =>
    have h_irrefl : ¬ isValidMove (initialState n) (initialState n) := by
      unfold isValidMove
      simp
    exact h_irrefl h1

@[blueprint (statement :=                                                                                                                                                    )]
def partnerMove : (n : ℕ) → GameString n → GameString n
| 0, s => s
| n+1, s =>
    let head := s ⟨0, Nat.zero_lt_succ _⟩
    if head = 0 then
      λ (i : Fin (n+1)) =>
        Fin.cases (0 : Fin 3) (λ (i' : Fin n) => partnerMove n (λ j => s (Fin.succ j)) i') i
    else
      λ (i : Fin (n+1)) =>
        Fin.cases (if head = 1 then (2 : Fin 3) else 1) (λ (i' : Fin n) => s (Fin.succ i')) i

@[blueprint (statement :=                                                       )]
lemma partnerMove_initial (n : ℕ) : partnerMove n (initialState n) = initialState n := by
  induction n with
  | zero =>
    simp [partnerMove]
  | succ n ih =>
    unfold partnerMove initialState
    simp
    apply funext; intro i
    have hgoal : ∀ i : Fin (n+1), Fin.cases (0 : Fin 3) (fun i' => partnerMove n (fun j => (0 : Fin 3)) i') i = (0 : Fin 3) := by
      intro i
      induction i using Fin.induction with
      | zero => simp [Fin.cases_zero]
      | succ i' ih' =>
        have h := congrArg (fun f => f i') ih
        simpa [initialState, Fin.cases_succ] using h
    exact hgoal i

@[blueprint
  (statement :=                                                                    )
  (proof :=                                                                                                                                                                             )]
lemma partnerMove_involution (n : ℕ) (s : GameString n) : partnerMove n (partnerMove n s) = s := by
  induction n with
  | zero =>
      simp [partnerMove]
  | succ n ih =>
      have h_cases : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by
        have := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2)
        exact this (s 0)
      rcases h_cases with h0|h1|h2
      · funext i
        refine Fin.cases ?_ (λ i' => ?_) i
        · simp [partnerMove, h0, Fin.cases_zero]
        · simp [partnerMove, h0, Fin.cases_succ, ih]
      · funext i
        refine Fin.cases ?_ (λ i' => ?_) i
        · simp [partnerMove, h1, Fin.cases_zero]
        · simp [partnerMove, h1, Fin.cases_succ]
      · funext i
        refine Fin.cases ?_ (λ i' => ?_) i
        · simp [partnerMove, h2, Fin.cases_zero]
        · simp [partnerMove, h2, Fin.cases_succ]

@[blueprint
  (statement :=                                                                              )
  (proof :=                                                                                                                                                                                       )]
lemma partnerMove_fixed_iff_initial (n : ℕ) (s : GameString n) : partnerMove n s = s ↔ s = initialState n := by
  induction n with
  | zero =>
    constructor
    · intro h; apply funext; intro i; fin_cases i
    · intro h; subst h; exact partnerMove_initial 0
  | succ n ih =>
    constructor
    · intro h
      have h0 : (partnerMove (Nat.succ n) s) 0 = s 0 := by rw [h]
      have h0val : (partnerMove (Nat.succ n) s) 0 = (if s 0 = 0 then 0 else (if s 0 = 1 then 2 else 1)) := by
        simp [partnerMove]
        split <;> simp
      have h0eq : (if s 0 = 0 then 0 else (if s 0 = 1 then 2 else 1)) = s 0 := by
        rw [← h0val, h0]
      by_cases hs0 : s 0 = 0
      ·
        have hsucc_val (i' : Fin n) : (partnerMove (Nat.succ n) s) (Fin.succ i') = partnerMove n (λ j => s (Fin.succ j)) i' := by
          simp [partnerMove, hs0, Fin.cases_succ]
        have hsucc (i' : Fin n) : (partnerMove (Nat.succ n) s) (Fin.succ i') = s (Fin.succ i') := by rw [h]
        have htail : partnerMove n (λ j => s (Fin.succ j)) = λ j => s (Fin.succ j) := by
          apply funext; intro i'
          rw [← hsucc_val i', hsucc i']
        have htail_init : (λ j => s (Fin.succ j)) = initialState n :=
          ((ih (λ j => s (Fin.succ j))).mp htail)
        apply funext; intro i
        have hi : s i = 0 := by
          refine Fin.induction (motive := λ i => s i = 0) ?_ ?_ i
          · exact hs0
          · intro i' _
            have := congr_fun htail_init i'
            simpa [initialState] using this
        simpa [initialState] using hi
      ·
        exfalso
        rw [if_neg hs0] at h0eq
        by_cases hs0_1 : s 0 = 1
        · rw [if_pos hs0_1] at h0eq
          rw [hs0_1] at h0eq
          have : (2 : Fin 3) ≠ 1 := by decide
          exact this h0eq
        · rw [if_neg hs0_1] at h0eq
          have hcases : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by
            have h_all : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
            exact h_all (s 0)
          rcases hcases with (h0' | h1' | h2')
          · exact hs0 h0'
          · exact hs0_1 h1'
          · rw [h2'] at h0eq
            have : (1 : Fin 3) ≠ 2 := by decide
            exact this h0eq
    · intro h; subst h; exact partnerMove_initial (Nat.succ n)

@[blueprint
  (statement :=                                                                                   )
  (proof :=                                                                                                                                                                       )]
lemma partnerMove_isValidMove (n : ℕ) (s : GameString n) (hs : s ≠ initialState n) : isValidMove s (partnerMove n s) := by
  induction n with
  | zero =>
    have h_eq : s = initialState 0 := by
      unfold GameString
      funext i; exact i.elim0
    exact absurd h_eq hs
  | succ n ih =>
    set head := s ⟨0, Nat.zero_lt_succ n⟩ with hhead_def
    unfold isValidMove
    constructor
    ·
      by_cases hhead0 : head = 0
      ·
        set tail := λ (j : Fin n) => s (Fin.succ j) with htail_def
        have htail_ne_initial : tail ≠ initialState n := by
          intro htail_eq
          apply hs
          unfold GameString
          funext i
          refine Fin.cases (motive := λ i => s i = 0) hhead0 ?_ i
          intro j
          have h := congrFun htail_eq j
          simpa [initialState, tail] using h
        have ih_tail := ih tail htail_ne_initial
        rcases ih_tail with ⟨h_unique, h_cond⟩
        rcases h_unique with ⟨j0, hj0, hunique⟩

        refine ⟨Fin.succ j0, ?_, ?_⟩
        ·
          have h0 : s 0 = 0 := by simpa [head] using hhead0
          have h_eq : partnerMove (n+1) s (Fin.succ j0) = partnerMove n tail j0 := by
            unfold partnerMove
            simp [h0, Fin.cases_succ]
            rw [partnerMove.eq_def]
            rfl
          dsimp [tail] at hj0
          simpa [tail, h_eq] using hj0
        ·
          intro i hi
          refine Fin.cases (motive := λ i => s i ≠ partnerMove (n+1) s i → i = Fin.succ j0) ?_ ?_ i hi
          · intro hi0
            have h_eq0 : s 0 = partnerMove (n+1) s 0 := by
              have h0 : s 0 = 0 := by simpa [head] using hhead0
              unfold partnerMove
              simp [h0, Fin.cases_zero]
            exfalso; exact hi0 h_eq0
          · intro j hi_succ
            have h_tail : tail j ≠ partnerMove n tail j := by
              have h0 : s 0 = 0 := by simpa [head] using hhead0
              unfold partnerMove at hi_succ
              simp [h0, Fin.cases_succ] at hi_succ
              simpa [tail] using hi_succ
            have h_j_eq_j0 : j = j0 := hunique j h_tail
            rw [h_j_eq_j0]
      ·
        refine ⟨0, ?_, ?_⟩
        ·
          have h0 : s 0 ≠ 0 := by simpa [head] using hhead0
          unfold partnerMove
          simp [h0, Fin.cases_zero]
          by_cases h1 : s 0 = 1
          · simp [h1]
          · simp [h1]
        ·
          intro i hi
          refine Fin.cases (motive := λ i => s i ≠ partnerMove (n+1) s i → i = 0) ?_ ?_ i hi
          · intro hi0; rfl
          · intro j hi_succ
            have h_eq_succ : s (Fin.succ j) = partnerMove (n+1) s (Fin.succ j) := by
              have h0 : s 0 ≠ 0 := by simpa [head] using hhead0
              unfold partnerMove
              simp [h0, Fin.cases_succ]
            exfalso; exact hi_succ h_eq_succ
    ·
      intro i hi
      by_cases hhead0 : head = 0
      ·
        set tail := λ (j : Fin n) => s (Fin.succ j) with htail_def
        have htail_ne_initial : tail ≠ initialState n := by
          intro htail_eq
          apply hs
          unfold GameString
          funext i
          refine Fin.cases (motive := λ i => s i = 0) hhead0 ?_ i
          intro j
          have h := congrFun htail_eq j
          simpa [initialState, tail] using h
        have ih_tail := ih tail htail_ne_initial
        rcases ih_tail with ⟨h_unique_tail, h_cond_tail⟩
        by_cases hi0 : i = 0
        · subst hi0
          have h_eq0 : s 0 = partnerMove (n+1) s 0 := by
            have h0 : s 0 = 0 := by simpa [head] using hhead0
            unfold partnerMove
            simp [h0, Fin.cases_zero]
          exfalso; exact hi h_eq0
        ·
          let j := Fin.pred i hi0
          have h_succ : i = Fin.succ j := (Fin.succ_pred i hi0).symm
          rw [h_succ] at hi

          have h0 : s 0 = 0 := by simpa [head] using hhead0
          have h_partner_succ : partnerMove (n+1) s (Fin.succ j) = partnerMove n tail j := by
            unfold partnerMove
            simp [h0, Fin.cases_succ]
            rw [partnerMove.eq_def]
            rfl
          rw [h_partner_succ] at hi

          have h_tail : tail j ≠ partnerMove n tail j := by
            simpa [tail] using hi
          have h_cond_j := h_cond_tail j h_tail

          rw [h_succ]

          simpa [tail, h_partner_succ] using h_cond_j
      ·
        have h0 : s 0 ≠ 0 := by simpa [head] using hhead0
        by_cases hi0 : i = 0
        · subst hi0

          have h_partner0 : partnerMove (n+1) s 0 = (if s 0 = 1 then (2 : Fin 3) else 1) := by
            unfold partnerMove
            simp [h0, Fin.cases_zero]
          rw [h_partner0]
          by_cases h1 : s 0 = 1
          · rw [h1]
            left; decide
          ·
            have h_cases : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by
              decide
            rcases h_cases (s 0) h0 with h1' | h2
            · contradiction
            · rw [h2]
              right; decide
        ·
          have h_eq_i : s i = partnerMove (n+1) s i := by

            let j := Fin.pred i hi0
            have h_succ : i = Fin.succ j := (Fin.succ_pred i hi0).symm
            rw [h_succ]
            have h0 : s 0 ≠ 0 := by simpa [head] using hhead0
            unfold partnerMove
            simp [h0, Fin.cases_succ]
          exfalso; exact hi h_eq_i

@[blueprint (statement :=                                            )]
lemma isValidGamePlay_nil (n : ℕ) : IsValidGamePlay ([] : List (GameString n)) := by
  refine ⟨?_, ?_⟩
  · exact List.Chain.nil
  · simp

@[blueprint
  (statement :=                                                                                                                                                                                  )
  (proof :=                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     )]
lemma alice_no_winning_strategy_from' (n : ℕ) (play : List (GameString n))
    (hvalid : IsValidGamePlay play)
    (hclosed : ∀ s ∈ (initialState n :: play), partnerMove n s ∈ (initialState n :: play))
    (hturn : play.length % 2 = 0) : ¬ HasWinningStrategy n play := by
  haveI : DecidableEq (GameString n) := by
    unfold GameString; infer_instance
  haveI : Fintype (GameString n) := by
    unfold GameString; infer_instance
  let unvisited (l : List (GameString n)) : Finset (GameString n) :=
    Finset.filter (λ s => s ∉ l) Finset.univ
  have h_card_decrease : ∀ (l : List (GameString n)) (x : GameString n),
      x ∉ l → Finset.card (unvisited (x :: l)) < Finset.card (unvisited l) := by
    intro l x hx
    have hx_mem : x ∈ unvisited l := by
      dsimp [unvisited]
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hx⟩
    have heq : unvisited (x :: l) = (unvisited l).erase x := by
      ext s; simp [unvisited, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, List.mem_cons]
    rw [heq]
    exact Finset.card_erase_lt_of_mem hx_mem
  have h_card_decrease_end : ∀ (l : List (GameString n)) (x : GameString n),
      x ∉ l → Finset.card (unvisited (l ++ [x])) < Finset.card (unvisited l) := by
    intro l x hx
    have h_eq : unvisited (l ++ [x]) = unvisited (x :: l) := by
      ext s; simp [unvisited, List.mem_append, Finset.mem_filter, Finset.mem_univ, and_comm]
    rw [h_eq]
    apply h_card_decrease l x hx
  let P (m : ℕ) : Prop := ∀ (play' : List (GameString n)),
      Finset.card (unvisited (initialState n :: play')) = m →
      IsValidGamePlay play' →
      (∀ s ∈ (initialState n :: play'), partnerMove n s ∈ (initialState n :: play')) →
      (play'.length % 2 = 0) → ¬ HasWinningStrategy n play'
  have h_P : ∀ m, (∀ m' < m, P m') → P m := by
    intro m IH
    intro play' hcard hvalid' hclosed' hturn'
    intro hwin
    cases hwin
    case win s hvalid_ext h_win =>

      have hs_ne_initial : s ≠ initialState n := by
        intro h_eq
        subst h_eq
        have h_nodup_dup : (initialState n :: (play' ++ [initialState n])).Nodup := hvalid_ext.2
        rw [← List.cons_append] at h_nodup_dup
        rcases List.nodup_append.mp h_nodup_dup with ⟨h_nodup1, h_nodup2, h_ne⟩
        have h_mem : initialState n ∈ (initialState n :: play') := by simp
        have h_mem_sing : initialState n ∈ ([initialState n] : List (GameString n)) := by simp
        apply h_ne (initialState n) h_mem (initialState n) h_mem_sing
        rfl

      have h_s_notin : s ∉ (initialState n :: play') := by
        have h_nodup_ext := hvalid_ext.2
        rw [← List.cons_append] at h_nodup_ext
        rcases List.nodup_append.mp h_nodup_ext with ⟨h_nodup1, h_nodup2, h_ne⟩
        intro hmem
        have h_mem_sing : s ∈ ([s] : List (GameString n)) := by simp
        apply h_ne s hmem s h_mem_sing
        rfl

      have h_partner_not_visited : partnerMove n s ∉ (initialState n :: play') := by
        intro h
        have h_s_visited : s ∈ (initialState n :: play') := by
          have h_closed := hclosed' (partnerMove n s) h
          rw [partnerMove_involution] at h_closed
          exact h_closed
        exact h_s_notin h_s_visited

      have h_s_ne_partner : s ≠ partnerMove n s := by
        intro h_eq
        have h_fixed := (partnerMove_fixed_iff_initial n s).mp h_eq.symm
        exact hs_ne_initial h_fixed

      have hvalid_ext2 : IsValidGamePlay (play' ++ [s, partnerMove n s]) := by
        refine ⟨?_, ?_⟩
        ·
          rw [List.Chain]
          have h_chain1 : List.IsChain isValidMove ((initialState n :: play') ++ [s]) :=
            hvalid_ext.1
          have h_chain_singleton : List.IsChain isValidMove [partnerMove n s] :=
            List.IsChain.singleton _
          have h_last : isValidMove s (partnerMove n s) :=
            partnerMove_isValidMove n s hs_ne_initial
          have h_eq : (initialState n :: (play' ++ [s, partnerMove n s])) =
              (((initialState n :: play') ++ [s]) ++ [partnerMove n s]) := by
            simp
          rw [h_eq]
          rw [List.isChain_append]
          refine ⟨h_chain1, h_chain_singleton, ?_⟩
          have h_getlast : ((initialState n :: play') ++ [s]).getLast? = some s := by
            rw [List.getLast?_append]; simp
          have h_head : [partnerMove n s].head? = some (partnerMove n s) := by simp
          rw [h_getlast, h_head]
          intro x hx
          simp at hx
          subst hx
          intro y hy
          simp at hy
          subst hy
          exact h_last
        ·
          rw [← List.cons_append]
          rw [List.nodup_append]
          refine ⟨hvalid'.2, ?_, ?_⟩
          · simp [h_s_ne_partner]
          · intro a ha b hb
            simp at hb
            rcases hb with (rfl | rfl)
            · intro heq; subst heq; exact h_s_notin ha
            · intro heq; subst heq; exact h_partner_not_visited ha

      have hclosed_ext : ∀ t ∈ (initialState n :: (play' ++ [s, partnerMove n s])),
          partnerMove n t ∈ (initialState n :: (play' ++ [s, partnerMove n s])) := by
        intro t ht
        simp [List.mem_cons, List.mem_append] at ht
        rcases ht with (rfl | ht')
        · rw [partnerMove_initial]
          simp
        · rcases ht' with (ht_play' | rfl | rfl)
          · have h_closed := hclosed' t (by
              simp [ht_play'])
            have h_cases := (List.mem_cons).mp h_closed
            rcases h_cases with (heq | hmem)
            · rw [heq]; simp
            · simp [hmem]
          · simp
          · rw [partnerMove_involution]
            simp

      have hturn_ext : (play' ++ [s, partnerMove n s]).length % 2 = 0 := by
        simp [hturn']

      let V0 := initialState n :: play'
      let V1 := V0 ++ [s]
      let V2 := V1 ++ [partnerMove n s]
      have h_partner_notin_V1 : partnerMove n s ∉ V1 := by
        intro h
        rcases List.mem_append.mp h with (h' | h_sing)
        · exact h_partner_not_visited h'
        · simp at h_sing
          exact h_s_ne_partner h_sing.symm
      have h_card_lt1 : Finset.card (unvisited V1) < Finset.card (unvisited V0) :=
        h_card_decrease_end V0 s h_s_notin
      have h_card_lt2 : Finset.card (unvisited V2) < Finset.card (unvisited V1) :=
        h_card_decrease_end V1 (partnerMove n s) h_partner_notin_V1
      have h_card_lt : Finset.card (unvisited V2) < Finset.card (unvisited V0) := by
        exact lt_trans h_card_lt2 h_card_lt1
      have h_eq_list : V2 = (initialState n :: (play' ++ [s, partnerMove n s])) := by
        simp [V0, V1, V2]
      rw [h_eq_list] at h_card_lt
      rw [hcard] at h_card_lt

      have h_no_win := IH (Finset.card (unvisited (initialState n :: (play' ++ [s, partnerMove n s]))))
        h_card_lt (play' ++ [s, partnerMove n s]) rfl hvalid_ext2 hclosed_ext hturn_ext
      have h_win2 : HasWinningStrategy n (play' ++ [s, partnerMove n s]) :=
        h_win (partnerMove n s) hvalid_ext2
      exact h_no_win h_win2
  have h_all : ∀ m, P m := by
    intro m; refine Nat.strong_induction_on m h_P
  exact h_all (Finset.card (unvisited (initialState n :: play))) play rfl hvalid hclosed hturn

@[blueprint
  (statement :=                                                                                    )
  (proof :=                                                                                                                                                                                                                                                    )]
lemma bob_wins (n : ℕ) (hn : 1 ≤ n) : ¬ AliceHasWinningStrategy n := by
  unfold AliceHasWinningStrategy
  have hvalid : IsValidGamePlay ([] : List (GameString n)) := isValidGamePlay_nil n
  have hclosed : ∀ s ∈ (initialState n :: [] : List (GameString n)), partnerMove n s ∈ (initialState n :: []) := by
    intro s hs
    have : s = initialState n := by simpa using hs
    subst this
    simp [partnerMove_initial n]
  have hturn : ([] : List (GameString n)).length % 2 = 0 := by simp
  exact alice_no_winning_strategy_from' n [] hvalid hclosed hturn

@[blueprint
  (statement :=                                                                                                                                                        )
  (proof :=                                                                                                    )]
theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) : putnam_2025_a3_solution n ↔ AliceHasWinningStrategy n := by
  have hbob : ¬ AliceHasWinningStrategy n := bob_wins n hn
  constructor
  · intro h; exfalso; exact h
  · intro h; exfalso; exact hbob h
