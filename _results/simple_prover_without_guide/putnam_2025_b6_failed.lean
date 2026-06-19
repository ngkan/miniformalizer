import Mathlib

open Real

noncomputable abbrev putnam_2025_b6_solution : ℝ := 1/4

theorem putnam_2025_b6 :
    IsGreatest
      {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
        ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}
      putnam_2025_b6_solution := by
  constructor
  ·
    let g : ℕ → ℕ := λ n => n^2
    refine ⟨g, ?_, ?_⟩
    ·
      intro n hn
      exact pow_pos hn 2
    ·
      intro n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hL : ((g (g n) : ℝ) ^ (1/4 : ℝ)) = (n : ℝ) := by
        dsimp [g]
        push_cast
        calc
          (((n:ℝ)^2)^2) ^ (1/4 : ℝ) = ((n:ℝ)^4) ^ (1/4 : ℝ) := by ring
          _ = ((n:ℝ)^(4 : ℝ)) ^ (1/4 : ℝ) := by norm_num
          _ = (n:ℝ) ^ ((4 : ℝ) * (1/4 : ℝ)) := by rw [rpow_mul (show (0 : ℝ) ≤ n by linarith) _]
          _ = (n:ℝ) ^ (1 : ℝ) := by ring
          _ = n := by rw [rpow_one]
      have hR : (g (n + 1 : ℕ) : ℝ) - (g n : ℝ) = (2 * (n : ℝ) + 1) := by
        dsimp [g]
        push_cast
        ring
      have hineq_n : (n : ℝ) ≤ 2 * (n : ℝ) + 1 := by
        nlinarith
      calc
        ((g (g n) : ℝ) ^ (1/4 : ℝ)) = (n : ℝ) := hL
        _ ≤ 2 * (n : ℝ) + 1 := hineq_n
        _ = (g (n + 1 : ℕ) : ℝ) - (g n : ℝ) := by symm; exact hR
  ·
    intro r hr
    rcases hr with ⟨g, hgpos, hineq⟩
    by_contra! hrgt

    let a : ℕ → ℕ := g
    have ha_pos : ∀ n, 0 < n → 0 < a n := hgpos
    have ha_ineq : ∀ n, 0 < n → ((a (a n) : ℝ) ^ r) ≤ (a (n + 1) : ℝ) - (a n : ℝ) := hineq
    have ha_rpos : 0 < r := by
      have hpos14 : (0:ℝ) < 1/4 := by norm_num
      exact lt_trans hpos14 hrgt
    have ha_nonneg : 0 ≤ r := by linarith

    have ha_ge_n : ∀ n, 0 < n → a n ≥ n := by
      intro n hnpos
      induction' n with k ih
      · exact absurd hnpos (lt_irrefl _)
      · by_cases hkpos : 0 < k
        · have hak_ge_k : a k ≥ k := ih hkpos
          have hineq_k : ((a (a k) : ℝ) ^ r) ≤ (a (k + 1) : ℝ) - (a k : ℝ) := ha_ineq k hkpos
          have ha_ak_pos : 0 < a (a k) := ha_pos (a k) (ha_pos k hkpos)
          have hpos : (0 : ℝ) < ((a (a k) : ℝ) ^ r) :=
            Real.rpow_pos_of_pos (by exact_mod_cast ha_ak_pos) r
          have hdiff_pos : 0 < (a (k + 1) : ℝ) - (a k : ℝ) := lt_of_lt_of_le hpos hineq_k
          have h_real_lt : (a k : ℝ) < (a (k + 1) : ℝ) := sub_pos.mp hdiff_pos
          have ha_kp1_gt_ak : a k < a (k + 1) := by exact_mod_cast h_real_lt
          have ha_kp1_ge_succ_ak : a k + 1 ≤ a (k + 1) := Nat.succ_le_of_lt ha_kp1_gt_ak
          have htmp : k + 1 ≤ a k + 1 := Nat.add_le_add_right hak_ge_k 1
          exact le_trans htmp ha_kp1_ge_succ_ak
        · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hkpos
          subst hk0
          exact ha_pos 1 (by norm_num)

    have ha_strict_mono : ∀ n, 0 < n → a n < a (n+1) := by
      intro n hn
      have hineq_n : ((a (a n) : ℝ) ^ r) ≤ (a (n+1) : ℝ) - (a n : ℝ) := ha_ineq n hn
      have ha_an_pos : 0 < a (a n) := ha_pos (a n) (ha_pos n hn)
      have hpos : (0 : ℝ) < ((a (a n) : ℝ) ^ r) :=
        Real.rpow_pos_of_pos (by exact_mod_cast ha_an_pos) r
      have hdiff_pos : 0 < (a (n+1) : ℝ) - (a n : ℝ) := lt_of_lt_of_le hpos hineq_n
      have h_real_lt : (a n : ℝ) < (a (n+1) : ℝ) := sub_pos.mp hdiff_pos
      exact_mod_cast h_real_lt

    have ha_mono : ∀ i j, 0 < i → i ≤ j → a i ≤ a j := by
      intro i j hi hij
      induction' hij with k hik ih
      · rfl
      · have hkpos : 0 < k := Nat.lt_of_lt_of_le hi hik
        have h_step : a k < a (k+1) := ha_strict_mono k hkpos
        exact le_trans ih (le_of_lt h_step)

    have ha_ae_self : ∀ n, 0 < n → a n ≤ a (a n) := by
      intro n hn
      have h_n_le_an : n ≤ a n := ha_ge_n n hn
      exact ha_mono n (a n) hn h_n_le_an

    have ha_ineq_simple : ∀ n, 0 < n → ((a n : ℝ) ^ r) ≤ (a (n+1) : ℝ) - (a n : ℝ) := by
      intro n hn
      have hineq_n := ha_ineq n hn
      have h_ae_ge_an : (a n : ℝ) ≤ (a (a n) : ℝ) := by exact_mod_cast ha_ae_self n hn
      have h_rpow_le : ((a n : ℝ) ^ r) ≤ ((a (a n) : ℝ) ^ r) :=
        Real.rpow_le_rpow (by exact_mod_cast (ha_pos n hn).le) h_ae_ge_an ha_nonneg
      linarith

    have ha_sum_ineq : ∀ n, 0 < n → (a (a n) : ℝ) - (a n : ℝ) ≥ ((a n : ℝ) - (n : ℝ)) * ((a (a n) : ℝ) ^ r) := by
      intro n hn
      have ha_n_ge_n : n ≤ a n := ha_ge_n n hn
      by_cases h_eq : n = a n
      · have ha_eq : a n = a (a n) := congrArg a h_eq
        have hzeroL : (a (a n) : ℝ) - (a n : ℝ) = 0 := by
          rw [← ha_eq]; simp
        have hzeroR : (a n : ℝ) - (n : ℝ) = 0 := by
          rw [h_eq, ← ha_eq]; simp
        rw [hzeroL, hzeroR, zero_mul]
      · have h_lt : n < a n := Nat.lt_of_le_of_ne ha_n_ge_n h_eq
        have h_telescope : (a (a n) : ℝ) - (a n : ℝ) = ∑ k ∈ Finset.Ico n (a n), ((a (k+1) : ℝ) - (a k : ℝ)) := by
          rw [Finset.sum_Ico_sub (fun k => (a k : ℝ)) ha_n_ge_n]
        rw [h_telescope]
        have h_each : ∀ k ∈ Finset.Ico n (a n), ((a (k+1) : ℝ) - (a k : ℝ)) ≥ ((a (a n) : ℝ) ^ r) := by
          intro k hk
          rcases Finset.mem_Ico.1 hk with ⟨hnk, hklt⟩
          have hkpos : 0 < k := by omega
          have h_ineq_k := ha_ineq k hkpos

          have ha_k_ge_a_n : a n ≤ a k := ha_mono n k hn hnk
          have ha_ak_ge_aan : a (a k) ≥ a (a n) := ha_mono (a n) (a k) (ha_pos n hn) ha_k_ge_a_n
          have h_rpow_le : ((a (a n) : ℝ) ^ r) ≤ ((a (a k) : ℝ) ^ r) :=
            Real.rpow_le_rpow (by exact_mod_cast (ha_pos (a n) (ha_pos n hn)).le)
              (by exact_mod_cast ha_ak_ge_aan) ha_nonneg
          linarith
        calc
          ∑ k ∈ Finset.Ico n (a n), ((a (k+1) : ℝ) - (a k : ℝ)) ≥
              ∑ k ∈ Finset.Ico n (a n), ((a (a n) : ℝ) ^ r) :=
            Finset.sum_le_sum (fun k hk => h_each k hk)
          _ = ((Finset.Ico n (a n)).card : ℝ) * ((a (a n) : ℝ) ^ r) := by simp
          _ = ((a n - n : ℕ) : ℝ) * ((a (a n) : ℝ) ^ r) := by rw [Nat.card_Ico, Nat.cast_sub ha_n_ge_n]
          _ = ((a n : ℝ) - (n : ℝ)) * ((a (a n) : ℝ) ^ r) := by
            rw [Nat.cast_sub ha_n_ge_n]

    have h_contra : False := by

      sorry
    exact h_contra