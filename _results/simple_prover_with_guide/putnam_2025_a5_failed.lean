import Mathlib

open Finset
open Equiv

abbrev putnam_2025_a5_solution : (n : ℕ) → Set (Fin n → ℤˣ) :=
  λ n => {s | (∀ i, s i = (-1 : ℤˣ) ^ i.val) ∨ (∀ i, s i = (-1 : ℤˣ) ^ (i.val + 1))}

def f (n : ℕ) (s : Fin n → ℤˣ) : ℕ :=
  Finset.card {σ : Equiv.Perm (Fin (n + 1)) |
    ∀ i : Fin n, 0 < (s i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ))}

def alt1 (n : ℕ) : Fin n → ℤˣ := λ i => (-1 : ℤˣ) ^ i.val
def alt2 (n : ℕ) : Fin n → ℤˣ := λ i => (-1 : ℤˣ) ^ (i.val + 1)

lemma mem_solution_iff (n : ℕ) (s : Fin n → ℤˣ) :
    s ∈ putnam_2025_a5_solution n ↔ (s = alt1 n) ∨ (s = alt2 n) := by
  constructor
  · intro h
    rcases h with (h | h)
    · left; ext i; simpa [alt1] using congrArg (fun x : ℤˣ => (x : ℤ)) (h i)
    · right; ext i; simpa [alt2] using congrArg (fun x : ℤˣ => (x : ℤ)) (h i)
  · intro h
    rcases h with (h | h)
    · left; intro i; rw [h]; rfl
    · right; intro i; rw [h]; rfl

lemma f_eq_f_neg (n : ℕ) (s : Fin n → ℤˣ) : f n s = f n (-s) := by
  let revPerm : Equiv.Perm (Fin (n+1)) := Fin.revPerm (n := n+1)
  have h_rev_val (a : Fin (n+1)) : ((Fin.rev a : ℤ) = (n : ℤ) - (a : ℤ)) := by
    have h := Fin.add_rev_cast a
    have h' : (a : ℤ) + ((Fin.rev a : ℤ)) = (n : ℤ) := by exact_mod_cast h
    linarith
  have key (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    (((revPerm * σ) i.succ : ℤ) - ((revPerm * σ) i.castSucc : ℤ)) =
    -(((σ i.succ : ℤ) - (σ i.castSucc : ℤ))) := by
    calc
      ((revPerm * σ) i.succ : ℤ) - ((revPerm * σ) i.castSucc : ℤ)
          = ((Fin.rev (σ i.succ) : ℤ) - (Fin.rev (σ i.castSucc) : ℤ)) := by
            simp [revPerm, Fin.revPerm]
      _ = ((n : ℤ) - (σ i.succ : ℤ)) - ((n : ℤ) - (σ i.castSucc : ℤ)) := by rw [h_rev_val, h_rev_val]
      _ = -(((σ i.succ : ℤ) - (σ i.castSucc : ℤ))) := by ring
  let φ : Equiv.Perm (Fin (n+1)) → Equiv.Perm (Fin (n+1)) := λ σ => revPerm * σ
  have h_rev_sq : revPerm * revPerm = (1 : Equiv.Perm (Fin (n+1))) := by
    ext i; simp [revPerm, Fin.revPerm]
  have hφ_injective : Function.Injective φ := by
    intro σ τ h
    dsimp [φ] at h
    calc
      σ = 1 * σ := by simp
      _ = (revPerm * revPerm) * σ := by rw [h_rev_sq]
      _ = revPerm * (revPerm * σ) := by group
      _ = revPerm * (revPerm * τ) := by rw [h]
      _ = (revPerm * revPerm) * τ := by group
      _ = 1 * τ := by rw [h_rev_sq]
      _ = τ := by simp
  let A : Finset (Equiv.Perm (Fin (n+1))) :=
    {σ | ∀ i : Fin n, 0 < (s i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ))}
  let B : Finset (Equiv.Perm (Fin (n+1))) :=
    {σ | ∀ i : Fin n, 0 < ((-s) i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ))}
  have h_image : Finset.image φ A = B := by
    ext σ
    constructor
    · intro hσ
      rcases Finset.mem_image.mp hσ with ⟨τ, hτ, rfl⟩
      have hτ_mem := hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτ_univ, hτ_cond⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i
      rw [key τ i]
      have h_neg : ((-s : Fin n → ℤˣ) i : ℤ) = -((s i : ℤ)) := by simp
      rw [h_neg]
      have h_diff := hτ_cond i
      have : (-(s i : ℤ)) * (-((τ i.succ : ℤ) - (τ i.castSucc : ℤ))) = (s i : ℤ) * ((τ i.succ : ℤ) - (τ i.castSucc : ℤ)) := by ring
      rw [this]
      exact h_diff
    · intro hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσ_univ, hσ_cond⟩
      let τ := revPerm * σ
      have hτ_cond : ∀ i : Fin n, 0 < (s i : ℤ) * ((τ i.succ : ℤ) - (τ i.castSucc : ℤ)) := by
        intro i
        calc
          0 < ((-s : Fin n → ℤˣ) i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ)) := hσ_cond i
          _ = (-(s i : ℤ)) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ)) := by simp
          _ = (-(s i : ℤ)) * (- -((σ i.succ : ℤ) - (σ i.castSucc : ℤ))) := by ring
          _ = (s i : ℤ) * (-((σ i.succ : ℤ) - (σ i.castSucc : ℤ))) := by ring
          _ = (s i : ℤ) * (((revPerm * σ) i.succ : ℤ) - ((revPerm * σ) i.castSucc : ℤ)) := by rw [key σ i]
          _ = (s i : ℤ) * ((τ i.succ : ℤ) - (τ i.castSucc : ℤ)) := rfl
      have hφτ : φ τ = σ := by
        dsimp [φ, τ]
        calc
          revPerm * (revPerm * σ) = (revPerm * revPerm) * σ := by group
          _ = 1 * σ := by rw [h_rev_sq]
          _ = σ := by simp
      have hτ_mem : τ ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_cond⟩
      exact Finset.mem_image.mpr ⟨τ, hτ_mem, hφτ⟩
  calc
    f n s = Finset.card A := rfl
    _ = Finset.card (Finset.image φ A) := by rw [Finset.card_image_of_injective A hφ_injective]
    _ = Finset.card B := by rw [h_image]
    _ = f n (-s) := rfl

theorem putnam_2025_a5
    (n : ℕ)
    (hn : 1 ≤ n)
    (s : Fin n → ℤˣ) :
    (∀ t : Fin n → ℤˣ, f n t ≤ f n s) ↔ s ∈ putnam_2025_a5_solution n := by

  refine ⟨?_, ?_⟩
  · intro h

    have h_alt1_max : ∀ t, f n t ≤ f n (alt1 n) := by

      induction' n with m ih generalizing s
      · intro t; exact le_of_eq (by
          unfold f; simp)
      ·
        sorry
    have h_eq_alt1_alt2 : f n (alt1 n) = f n (alt2 n) := by
      have h_neg : alt2 n = - alt1 n := by
        ext i; simp [alt1, alt2]
      rw [h_neg, f_eq_f_neg n (alt1 n)]
    rcases mem_solution_iff n s with |>.mp <|> ?_
    ·
      have h_not_alt : s ≠ alt1 n ∧ s ≠ alt2 n := by

        sorry

      have h_le : f n s ≤ f n (alt1 n) := h_alt1_max s

      by_cases h_eq : f n s = f n (alt1 n)
      ·
        sorry
      · apply h (alt1 n)
        omega
    · exact sorry
  · intro h_alt
    rcases mem_solution_iff n s |>.mpr h_alt with (h_eq1 | h_eq2)
    · subst h_eq1
      intro t

      sorry
    · subst h_eq2
      intro t
      have h_eq_alt1_alt2 : f n (alt1 n) = f n (alt2 n) := by
        have h_neg : alt2 n = - alt1 n := by
          ext i; simp [alt1, alt2]
        rw [h_neg, f_eq_f_neg n (alt1 n)]
      rw [h_eq_alt1_alt2]

      sorry