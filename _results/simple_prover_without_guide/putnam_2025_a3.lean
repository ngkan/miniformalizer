import Mathlib

open Finset Function

abbrev putnam_2025_a3_solution : ℕ → Prop := λ _ => False

def GameString (n : ℕ) := Fin n → Fin 3

def initialState (n : ℕ) : GameString n := fun _ => 0

def isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)

def IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  play.Chain isValidMove (initialState n) ∧
  (initialState n :: play).Nodup

inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play

def AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []

instance (n : ℕ) : DecidableEq (GameString n) := by
  unfold GameString; infer_instance

instance (n : ℕ) : Fintype (GameString n) := by
  unfold GameString; infer_instance

instance (n : ℕ) : Nonempty (GameString n) := ⟨initialState n⟩

@[ext] lemma GameString.ext {n : ℕ} (s t : GameString n) (h : ∀ i, s i = t i) : s = t := by
  funext i; exact h i

def flip3 (x : Fin 3) : Fin 3 :=
  match x with
  | 1 => 2
  | 2 => 1
  | 0 => 0

@[simp] lemma flip3_1 : flip3 1 = 2 := rfl
@[simp] lemma flip3_2 : flip3 2 = 1 := rfl
@[simp] lemma flip3_0 : flip3 0 = 0 := rfl

lemma flip3_ne_zero {x : Fin 3} (hx : x ≠ 0) : flip3 x ≠ 0 := by
  have hcases : x = 1 ∨ x = 2 := by
    have : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    exact this x hx
  rcases hcases with (h|h) <;> rw [h] <;> simp

lemma flip3_flip3 (x : Fin 3) : flip3 (flip3 x) = x := by
  have : ∀ x : Fin 3, flip3 (flip3 x) = x := by decide
  exact this x

lemma flip3_ne_self {x : Fin 3} (hx : x ≠ 0) : flip3 x ≠ x := by
  have hcases : x = 1 ∨ x = 2 := by
    have : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    exact this x hx
  rcases hcases with (h|h) <;> rw [h] <;> simp

def f {n : ℕ} (s : GameString n) : GameString n :=
  if h : ∃ i : Fin n, s i ≠ 0 then
    let i := Fin.find (λ i : Fin n => s i ≠ 0) h
    update s i (flip3 (s i))
  else s

lemma f_ne_zero {n : ℕ} (s : GameString n) (hs : s ≠ initialState n) : f s ≠ initialState n := by
  intro hzero
  have hzero' : f s = fun _ => 0 := by simpa [initialState] using hzero
  by_cases h : ∃ i : Fin n, s i ≠ 0
  · let i0 := Fin.find (λ i : Fin n => s i ≠ 0) h
    have hi0 : s i0 ≠ 0 := Fin.find_spec h
    have h_fs : f s = update s i0 (flip3 (s i0)) := by
      unfold f; rw [dif_pos h]
    have hzero_i : f s i0 = 0 := by simpa using congrFun hzero' i0
    rw [h_fs] at hzero_i
    rw [Function.update_self] at hzero_i
    have htemp : flip3 (s i0) ≠ 0 := flip3_ne_zero hi0
    exact htemp hzero_i
  · have hzero_s : s = initialState n := by
      funext i; simp [initialState]
      by_contra hne; apply h; exact ⟨i, hne⟩
    exfalso; exact hs hzero_s

lemma isValidMove_f {n : ℕ} (s : GameString n) (hs : s ≠ initialState n) : isValidMove s (f s) := by
  by_cases h : ∃ i : Fin n, s i ≠ 0
  · let i0 := Fin.find (λ i : Fin n => s i ≠ 0) h
    have hi0 : s i0 ≠ 0 := Fin.find_spec h
    have h_fs : f s = update s i0 (flip3 (s i0)) := by
      unfold f; rw [dif_pos h]
    rw [h_fs]
    refine ⟨?_, ?_⟩
    · refine ⟨i0, ?_, ?_⟩
      · simp [Function.update_self]
        apply Ne.symm; exact flip3_ne_self hi0
      · intro j hjdiff
        by_contra hne
        have hji : j ≠ i0 := hne
        rw [Function.update_of_ne hji] at hjdiff
        exact hjdiff rfl
    · intro j hjdiff
      have hji : j = i0 := by
        by_contra hne
        rw [Function.update_of_ne hne] at hjdiff
        exact hjdiff rfl
      subst hji
      rw [Function.update_self] at hjdiff
      have hcases : s i0 = 1 ∨ s i0 = 2 := by
        have : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
        exact this (s i0) hi0
      rcases hcases with (h'|h')
      · rw [h']; simp
      · rw [h']; simp
  · have hzero : s = initialState n := by
      funext i; simp [initialState]
      by_contra hne; apply h; exact ⟨i, hne⟩
    exfalso; exact hs hzero

lemma f_f {n : ℕ} (s : GameString n) : f (f s) = s := by
  by_cases h : ∃ i : Fin n, s i ≠ 0
  · let i := Fin.find (λ i : Fin n => s i ≠ 0) h
    have hi : s i ≠ 0 := Fin.find_spec h
    have h_fs : f s = update s i (flip3 (s i)) := by
      unfold f; rw [dif_pos h]
    have h_fs_i : f s i ≠ 0 := by
      rw [h_fs, Function.update_self]
      exact flip3_ne_zero hi
    have h_s_zero_before : ∀ j < i, s j = 0 := by
      intro j hjlt
      by_contra hne
      have h_find_min := Fin.find_min h hjlt
      exact h_find_min hne
    have h_fs_zero_before : ∀ j < i, f s j = 0 := by
      intro j hjlt
      rw [h_fs, Function.update_of_ne (ne_of_lt hjlt), h_s_zero_before j hjlt]
    have h_fs_exists : ∃ i' : Fin n, f s i' ≠ 0 := ⟨i, h_fs_i⟩
    have h_fs_find : Fin.find (λ i' : Fin n => f s i' ≠ 0) h_fs_exists = i := by
      apply le_antisymm
      · exact Fin.find_le (p := λ i' : Fin n => f s i' ≠ 0) h_fs_i
      · by_contra hgt
        have hlt : Fin.find (λ i' : Fin n => f s i' ≠ 0) h_fs_exists < i := Fin.not_le.mp hgt
        have hspec := Fin.find_spec h_fs_exists
        have hzero : f s (Fin.find (λ i' : Fin n => f s i' ≠ 0) h_fs_exists) = 0 := h_fs_zero_before _ hlt
        exact hspec hzero
    have h_ffs : f (f s) = update (f s) i (flip3 (f s i)) := by
      rw [f, dif_pos h_fs_exists]
      simp [h_fs_find]
    rw [h_ffs, h_fs, Function.update_self, flip3_flip3]

    ext k; by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  · have hzero : s = initialState n := by
      funext i; simp [initialState]
      by_contra hne; apply h; exact ⟨i, hne⟩
    rw [hzero]
    simp [f, initialState]

lemma f_injective {n : ℕ} (s t : GameString n) (hs : s ≠ initialState n) (ht : t ≠ initialState n) (h : f s = f t) : s = t := by
  calc
    s = f (f s) := by rw [f_f]
    _ = f (f t) := by rw [h]
    _ = t := by rw [f_f]

lemma chain_snoc {α : Type} (R : α → α → Prop) (a0 : α) (l : List α) (b : α) :
    l.Chain R a0 → R (List.getLast (a0 :: l) (by simp)) b → (l ++ [b]).Chain R a0 := by
  induction l generalizing a0 with
  | nil =>
    intro hchain hR

    exact List.Chain.cons hR List.Chain.nil
  | cons x xs ih =>
    intro hchain hR
    dsimp only [List.Chain] at hchain
    cases hchain with
    | cons_cons hR0 hchain' =>

      have hR_last : R (List.getLast (x :: xs) (by simp)) b := by
        simpa [List.getLast] using hR
      have hchain_snoc := ih x hchain' hR_last

      exact List.Chain.cons hR0 hchain_snoc

lemma nodup_snoc {α : Type} [DecidableEq α] (l : List α) (a : α) (h_nodup : l.Nodup) (h_not_mem : a ∉ l) :
    (l ++ [a]).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases (List.nodup_cons.mp h_nodup) with ⟨hx_not_mem, h_nodup_xs⟩
    refine (List.nodup_cons.mpr ?_)
    refine ⟨?_, ih h_nodup_xs ?_⟩
    · intro hx_mem
      apply hx_not_mem
      rcases List.mem_append.mp hx_mem with (hx_mem' | hx_mem')
      · exact hx_mem'
      · rcases List.mem_singleton.mp hx_mem' with (rfl)

        exfalso; apply h_not_mem; simp
    · intro ha_mem
      apply h_not_mem
      exact List.mem_cons_of_mem _ ha_mem

theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    putnam_2025_a3_solution n ↔ AliceHasWinningStrategy n := by
  unfold putnam_2025_a3_solution AliceHasWinningStrategy
  constructor
  · intro h; exfalso; exact h
  · intro h

    let card := Fintype.card (GameString n)
    have hcard_pos : 0 < card := Fintype.card_pos

    have h_exists_long_play : ∀ k : ℕ, ∃ play : List (GameString n),
        IsValidGamePlay play ∧ HasWinningStrategy n play ∧ play.length = 2*k ∧
        (∀ x, f x ∈ (initialState n :: play) → x ∈ (initialState n :: play)) := by
      intro k
      induction k with
      | zero =>
        refine ⟨[], ?_, h, rfl, ?_⟩
        · refine ⟨?_, ?_⟩
          · exact List.Chain.nil
          · simp [initialState]
        · intro x hx

          by_cases hx0 : x = initialState n
          · simpa [hx0]
          · have hfx0 : f x = initialState n := by

              simpa using hx
            exfalso; apply f_ne_zero x hx0 hfx0
      | succ k ih =>
        rcases ih with ⟨play, hplay, hwin, hlen, hinv⟩
        rcases hwin with ⟨hplay', a, hvalid, hnext⟩

        have ha_ne_zero : a ≠ initialState n := by
          rcases hvalid with ⟨hchain, hnodup⟩
          intro heq; subst heq
          rcases (List.nodup_cons.mp hnodup) with ⟨hne, hnodup_tail⟩
          apply hne; simp
        set b := f a with hb_def
        have hb_valid_move : isValidMove a b := isValidMove_f a ha_ne_zero
        have hb_ne_zero : b ≠ initialState n := f_ne_zero a ha_ne_zero
        have ha_ne_b : a ≠ b := by
          rcases hb_valid_move with ⟨h_exists, _⟩
          rcases h_exists with ⟨i, hi, _⟩
          intro heq; apply hi; rw [heq]

        have h_valid_ext : IsValidGamePlay (play ++ [a, b]) := by
          rcases hplay with ⟨hchain_play, hnodup_play⟩
          rcases hvalid with ⟨hchain_ext, hnodup_ext⟩
          refine ⟨?_, ?_⟩
          ·
            have hchain_goal : List.Chain isValidMove (initialState n) ((play ++ [a]) ++ [b]) :=
              chain_snoc isValidMove (initialState n) (play ++ [a]) b hchain_ext (by
                have hlast : List.getLast (initialState n :: (play ++ [a])) (by simp) = a := by simp
                rw [hlast]
                exact hb_valid_move)
            simpa [List.append_assoc] using hchain_goal
          ·

            have hb_not_mem : b ∉ (initialState n :: play ++ [a]) := by
              intro hmem
              rcases List.mem_append.mp hmem with (hmem' | hmem')
              ·
                rcases List.mem_cons.mp hmem' with (heq | hmem_play)
                ·
                  exact hb_ne_zero heq
                ·
                  have ha_mem : a ∈ (initialState n :: play) := hinv a (by

                    rw [← hb_def]
                    exact List.mem_cons_of_mem _ hmem_play)

                  rcases (List.nodup_cons.mp hnodup_ext) with ⟨hzero_not_mem, hnodup_tail⟩

                  rcases (List.nodup_append.mp hnodup_tail) with ⟨hnodup_play, hnodup_singleton, hdisjoint⟩

                  have ha_not_mem : a ∉ play := by
                    intro ha_mem_play
                    have hcontra := hdisjoint a ha_mem_play a (by simp)
                    exact hcontra rfl

                  rcases ((List.mem_cons (a := a) (b := initialState n) (l := play)).mp ha_mem) with (ha_eq_zero | ha_mem_play)
                  · exact ha_ne_zero ha_eq_zero
                  · exact ha_not_mem ha_mem_play
              ·
                have hba : b = a := List.mem_singleton.mp hmem'
                exact ha_ne_b hba.symm

            simpa [List.append_assoc] using nodup_snoc (initialState n :: (play ++ [a])) b hnodup_ext hb_not_mem
        have hwin_ext : HasWinningStrategy n (play ++ [a, b]) := hnext b h_valid_ext

        have hinv_ext : ∀ x, f x ∈ (initialState n :: play ++ [a, b]) → x ∈ (initialState n :: play ++ [a, b]) := by
          intro x hx_mem
          rcases List.mem_append.mp hx_mem with (hx_mem' | hx_mem')
          ·
            rcases ((List.mem_cons (a := x) (b := initialState n) (l := play)).mp (hinv x hx_mem')) with (hx_eq_zero | hx_mem_play)
            ·
              simp [hx_eq_zero]
            ·
              have : x ∈ play ++ [a, b] := List.mem_append_left _ hx_mem_play
              exact List.mem_cons_of_mem _ this
          ·
            rcases List.mem_cons.mp hx_mem' with (hx_eq_a | hx_mem_b)
            ·

              have hx_eq_b : x = b := by
                calc
                  x = f (f x) := by rw [f_f]
                  _ = f a := by rw [hx_eq_a]
                  _ = b := rfl
              rw [hx_eq_b]
              simp
            ·
              have hx_eq_b : f x = b := List.mem_singleton.mp hx_mem_b
              have h_fx_eq_fa : f x = f a := by
                rw [hx_eq_b, hb_def]
              have hx_ne_zero : x ≠ initialState n := by
                intro hx0; subst hx0
                have hzero : f (initialState n) = initialState n := by simp [f, initialState]
                rw [hzero] at hx_eq_b
                exact hb_ne_zero hx_eq_b.symm
              have hx_eq_a : x = a := f_injective x a hx_ne_zero ha_ne_zero h_fx_eq_fa
              rw [hx_eq_a]
              simp
        have hlen_ext : (play ++ [a, b]).length = 2*(k+1) := by
          rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, hlen]
          omega
        refine ⟨play ++ [a, b], h_valid_ext, hwin_ext, hlen_ext, hinv_ext⟩

    let k := Fintype.card (GameString n) + 1
    rcases h_exists_long_play k with ⟨play, hplay, hwin, hlen, hinv⟩
    rcases hplay with ⟨hchain, hnodup⟩

    let card := Fintype.card (GameString n)
    have h_len_le : play.length + 1 ≤ card := by
      classical
      let s : Finset (GameString n) := (initialState n :: play).toFinset
      have hcard_s : s.card ≤ card := Finset.card_le_univ s
      have hlen_s : s.card = play.length + 1 := by
        rw [List.toFinset_card_of_nodup hnodup, List.length_cons]
      rw [hlen_s] at hcard_s
      exact hcard_s
    rw [hlen] at h_len_le

    omega