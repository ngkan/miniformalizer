import Mathlib

open Finset BigOperators

def modInv (p : ℕ) (k : ℕ) : ℕ := ZMod.val ((k : ZMod p)⁻¹)

def descentCount (p : ℕ) : ℕ :=
  #{k ∈ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k}

theorem putnam_2025_b5
    (p : ℕ)
    (hp_prime : p.Prime)
    (hp_gt : 3 < p) :
    (p : ℚ) / 4 - 1 < descentCount p := by
  have hp_pos : 0 < p := by linarith
  have hp_gt1 : 1 < p := by linarith
  have hp_fact_prime : Fact (Nat.Prime p) := Fact.mk hp_prime
  have hp_fact_gt1 : Fact (1 < p) := Fact.mk hp_gt1

  let I : ℕ → ℕ := modInv p
  have hI_range (k : ℕ) : I k < p := by
    dsimp [I, modInv]
    exact ZMod.val_lt _
  have hI0 : I 0 = 0 := by
    dsimp [I, modInv]; simp
  have hI1 : I 1 = 1 := by
    dsimp [I, modInv]
    simp [ZMod.val_one p]
  have hIp1 : I (p-1) = p-1 := by
    dsimp [I, modInv]
    have h : ((p-1 : ℕ) : ZMod p) = -1 := by
      have hp1 : 1 ≤ p := by linarith
      rw [Nat.cast_sub hp1, Nat.cast_one]
      have hp0 : (p : ZMod p) = 0 := by simp
      rw [hp0]
      simp
    rw [h]
    have h_inv : (-1 : ZMod p)⁻¹ = -1 := by
      apply inv_eq_of_mul_eq_one_left
      ring
    rw [h_inv]
    have hp_succ : ∃ n, p = Nat.succ n := ⟨p-1, by omega⟩
    rcases hp_succ with ⟨n, hn⟩
    subst hn
    have hsub : Nat.succ n - 1 = n := by omega
    rw [hsub]
    exact ZMod.val_neg_one n

  let g : ℕ → ℕ := fun k =>
    let a := I k
    let b := I (k-1)
    if a ≥ b then a - b else p + a - b

  have hg_mod (k : ℕ) : (g k : ZMod p) = (I k : ZMod p) - (I (k-1) : ZMod p) := by
    unfold g
    by_cases h : I k ≥ I (k-1)
    · simp [h, Nat.cast_sub h]
    · have h2 : p + I k ≥ I (k-1) := by
        have hlt : I k < I (k-1) := Nat.lt_of_not_ge h
        have hIk_lt_p : I k < p := hI_range k
        have hIk1_lt_p : I (k-1) < p := hI_range (k-1)
        omega
      have hp : (p : ZMod p) = 0 := by simp
      simpa [h, h2, hp, Nat.cast_sub h2]

  let hm : ℕ → ℕ := fun m => ∑ k ∈ Finset.Icc 1 m, g k

  let t : ℕ → ℕ := fun k => if I k < I (k-1) then 1 else 0

  have h_g_add (k : ℕ) : (g k : ℤ) + (I (k-1) : ℤ) = (I k : ℤ) + (p : ℤ) * (t k : ℤ) := by
    dsimp [t, g]
    by_cases h : I k ≥ I (k-1)
    · have h_not_lt : ¬ (I k < I (k-1)) := by omega
      simp [h, h_not_lt, Nat.cast_sub h]
    · have hlt : I k < I (k-1) := Nat.lt_of_not_ge h
      have h2 : p + I k ≥ I (k-1) := by
        have hIk_lt_p : I k < p := hI_range k
        have hIk1_lt_p : I (k-1) < p := hI_range (k-1)
        omega
      simp [h, hlt, h2, Nat.cast_sub h2]
      ring

  have h_telescope (m : ℕ) : (∑ k ∈ Icc 1 m, ((I k : ℤ) - (I (k-1) : ℤ))) = (I m : ℤ) - (I 0 : ℤ) := by
    induction' m with m ih
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega) (fun k => (I k : ℤ) - (I (k-1) : ℤ))]
      rw [ih]
      have hsub : (m+1 : ℕ) - 1 = m := by omega
      rw [hsub]
      abel

  have ht_sum : (∑ k ∈ Icc 1 (p-1), t k) = descentCount p := by
    rw [Finset.sum_boole]
    dsimp [descentCount, modInv, I]

    apply Finset.card_bij (fun k hk => k-1)
    · intro k hk
      rw [Finset.mem_filter] at hk
      rcases hk with ⟨hk_mem, hk_lt⟩
      have hk_range := Finset.mem_Icc.1 hk_mem
      rcases hk_range with ⟨hk1, hk2⟩

      have hk_ge2 : 2 ≤ k := by
        by_contra! h_bad
        have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        dsimp [I, modInv] at hk_lt
        simp at hk_lt
      have hk1' : 1 ≤ k-1 := by omega
      have hk2' : k-1 ≤ p-2 := by omega
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_Icc]
        exact And.intro hk1' hk2'
      · have : (k-1 : ℕ) + 1 = k := by omega
        rw [this]
        exact hk_lt
    · intro a ha b hb h_eq
      rw [Finset.mem_filter] at ha hb
      rcases ha with ⟨ha_mem, ha_lt⟩
      rcases hb with ⟨hb_mem, hb_lt⟩
      have ha_range := Finset.mem_Icc.1 ha_mem
      have hb_range := Finset.mem_Icc.1 hb_mem
      rcases ha_range with ⟨ha1, ha2⟩
      rcases hb_range with ⟨hb1, hb2⟩
      omega
    · intro b hb
      rw [Finset.mem_filter] at hb
      rcases hb with ⟨hb_mem, hb_lt⟩
      have hb_range := Finset.mem_Icc.1 hb_mem
      rcases hb_range with ⟨hb1, hb2⟩
      refine ⟨b+1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · rw [Finset.mem_Icc]
          constructor <;> omega
        · have : (b+1 : ℕ) - 1 = b := by omega
          rw [this]
          exact hb_lt
      · omega

  have h_sum_eq : hm (p-1) = (p-1) + p * descentCount p := by

    have h_sum_eq_int : (hm (p-1) : ℤ) = ((p-1 : ℕ) : ℤ) + (p : ℤ) * (descentCount p : ℤ) := by
      calc
        (hm (p-1) : ℤ) = (∑ k ∈ Icc 1 (p-1), (g k : ℤ)) := by simp [hm]
        _ = ∑ k ∈ Icc 1 (p-1), ((I k : ℤ) + (p : ℤ) * (t k : ℤ) - (I (k-1) : ℤ)) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have h_eq := h_g_add k
          linarith
        _ = (∑ k ∈ Icc 1 (p-1), ((I k : ℤ) - (I (k-1) : ℤ))) + (p : ℤ) * (∑ k ∈ Icc 1 (p-1), (t k : ℤ)) := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          ring
        _ = ((I (p-1) : ℤ) - (I 0 : ℤ)) + (p : ℤ) * (∑ k ∈ Icc 1 (p-1), (t k : ℤ)) := by
          rw [h_telescope (p-1)]
        _ = ((p-1 : ℕ) : ℤ) + (p : ℤ) * (∑ k ∈ Icc 1 (p-1), (t k : ℤ)) := by
          rw [hIp1, hI0]
          simp
        _ = ((p-1 : ℕ) : ℤ) + (p : ℤ) * (descentCount p : ℤ) := by
          rw [← Nat.cast_sum, ht_sum]

    apply (Nat.cast_inj (R := ℤ)).mp
    simpa [Nat.cast_add, Nat.cast_mul] using h_sum_eq_int

  have h_div4 : 4 ∣ p^2 - 1 := by
    have hp_odd : Odd p := Nat.Prime.odd_of_ne_two hp_prime (by linarith)
    rcases hp_odd with ⟨k, hk⟩
    rw [hk]

    have h_expand : (2*k+1)^2 - 1 = 4*k*(k+1) := by
      have h : (2*k+1)^2 = 4*k^2 + 4*k + 1 := by
        ring
      rw [h]
      rw [Nat.add_sub_cancel]
      apply (Nat.cast_inj (R := ℤ)).mp
      push_cast
      ring
    rw [h_expand]
    use k*(k+1)
    ring

  have h_bound_mul : p^2 - 1 ≤ 4 * hm (p-1) := by

    sorry

  have h_final : (p : ℚ) / 4 - 1 < descentCount p := by
    set d := descentCount p with hd
    have h_eq : hm (p-1) = (p-1) + p * d := h_sum_eq

    have h_eq_rat : (hm (p-1) : ℚ) = ((p : ℚ) - 1) + (p : ℚ) * (d : ℚ) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) h_eq
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)] using h
    have h_bound_rat : ((p : ℚ)^2 - 1) / 4 ≤ (hm (p-1) : ℚ) := by

      have h := h_bound_mul
      have h' : (p : ℚ)^2 - 1 ≤ 4 * (hm (p-1) : ℚ) := by
        exact_mod_cast h
      linarith

    have h_ineq_rat : ((p : ℚ)^2 - 1) / 4 ≤ ((p : ℚ) - 1) + (p : ℚ) * (d : ℚ) := by
      linarith

    by_contra! hbad

    have h_mul_rat : (d : ℚ) ≤ (p : ℚ)/4 - 1 := hbad
    have h_mul_rat' : 4*(d : ℚ) ≤ (p : ℚ) - 4 := by linarith

    have h_ineq2 : ((p : ℚ)^2 - 1) / 4 ≤ ((p : ℚ) - 1) + (p : ℚ) * (d : ℚ) := h_ineq_rat

    have h_mul : (p : ℚ)^2 - 1 ≤ 4*((p : ℚ) - 1) + 4*(p : ℚ)*(d : ℚ) := by linarith

    have h_mul2 : 4*(p : ℚ)*(d : ℚ) ≤ (p : ℚ)*((p : ℚ) - 4) := by
      nlinarith

    have h_contra : (p : ℚ)^2 - 1 ≤ 4*((p : ℚ) - 1) + (p : ℚ)*((p : ℚ) - 4) := by
      linarith

    nlinarith
  exact h_final