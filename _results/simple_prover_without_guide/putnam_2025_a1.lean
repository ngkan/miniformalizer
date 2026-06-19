import Mathlib

theorem putnam_2025_a1
  (m n : ℕ → ℕ)
  (hm : ∀ k : ℕ, 0 < m k)
  (hn : ∀ k : ℕ, 0 < n k)
  (h_distinct : m 0 ≠ n 0)
  (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
  (h_recurrence : ∀ k : ℕ,
    (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
  {k : ℕ | ¬ Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite :=
by

  have h_cross_ℕ : ∀ k, m (k+1) * (2*n k + 1) = n (k+1) * (2*m k + 1) := by
    intro k
    have h_denom1 : (n (k+1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hn (k+1)))
    have h_denom2 : (2 * (n k : ℚ) + 1) ≠ 0 := by
      intro hzero
      have : (0 : ℚ) < 2 * (n k : ℚ) + 1 := by
        have hnpos : 0 < (n k : ℚ) := Nat.cast_pos.mpr (hn k)
        nlinarith
      nlinarith
    have h_eq_div := h_recurrence k
    rw [div_eq_div_iff h_denom1 h_denom2] at h_eq_div

    rw [mul_comm (2*(m k : ℚ)+1) ((n (k+1) : ℚ))] at h_eq_div
    apply (Nat.cast_inj (R := ℚ)).mp
    push_cast
    exact h_eq_div

  have h_coprime_succ : ∀ k, Nat.Coprime (m (k+1)) (n (k+1)) := by
    intro k
    apply h_coprime (k+1)
    exact Nat.succ_pos k

  let g (k : ℕ) : ℕ := Nat.gcd (2*m k + 1) (2*n k + 1)

  have h_gcd_eq_mul : ∀ k, 2*m k + 1 = g k * m (k+1) ∧ 2*n k + 1 = g k * n (k+1) := by
    intro k
    have hg_dvd_m : g k ∣ 2*m k + 1 := Nat.gcd_dvd_left _ _
    have hg_dvd_n : g k ∣ 2*n k + 1 := Nat.gcd_dvd_right _ _
    rcases hg_dvd_m with ⟨a, ha⟩
    rcases hg_dvd_n with ⟨b, hb⟩

    have ha_cop_b : Nat.Coprime a b := by
      have hg_gcd : Nat.gcd (g k * a) (g k * b) = g k * Nat.gcd a b := Nat.gcd_mul_left (g k) a b
      have hg_def : g k = Nat.gcd (2*m k + 1) (2*n k + 1) := rfl
      rw [ha, hb] at hg_def
      rw [hg_gcd] at hg_def

      have hg_pos : 0 < g k := by
        apply Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
      have htemp : g k * 1 = g k * Nat.gcd a b := by
        rw [mul_one]
        exact hg_def
      exact ((Nat.mul_right_inj (ne_of_gt hg_pos)).mp htemp).symm

    have h_cross := h_cross_ℕ k
    rw [ha, hb] at h_cross

    have hg_pos : 0 < g k := by
      apply Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
    have h_eq_mul : m (k+1) * b = n (k+1) * a := by
      have htemp : g k * (m (k+1) * b) = g k * (n (k+1) * a) := by
        calc
          g k * (m (k+1) * b) = m (k+1) * (g k * b) := by ring
          _ = n (k+1) * (g k * a) := by
            simpa [ha, hb] using h_cross_ℕ k
          _ = g k * (n (k+1) * a) := by ring
      exact (Nat.mul_right_inj (ne_of_gt hg_pos)).mp htemp
    have h_cop := h_coprime_succ k
    have ha_dvd_m : a ∣ m (k+1) := by
      have ha_dvd_mb : a ∣ m (k+1) * b := by
        rw [h_eq_mul]
        exact ⟨n (k+1), by ring⟩
      exact ha_cop_b.dvd_of_dvd_mul_right ha_dvd_mb
    have hm_dvd_a : m (k+1) ∣ a := by
      have hm_dvd_na : m (k+1) ∣ n (k+1) * a := by
        rw [← h_eq_mul]
        exact ⟨b, by ring⟩

      rw [mul_comm (n (k+1))] at hm_dvd_na
      exact h_cop.dvd_of_dvd_mul_right hm_dvd_na
    have ha_eq_m : a = m (k+1) := Nat.dvd_antisymm ha_dvd_m hm_dvd_a
    have hb_dvd_n : b ∣ n (k+1) := by
      have hb_dvd_na : b ∣ n (k+1) * a := by
        rw [← h_eq_mul]
        exact ⟨m (k+1), by ring⟩

      exact ha_cop_b.symm.dvd_of_dvd_mul_right hb_dvd_na
    have hn_dvd_b : n (k+1) ∣ b := by
      have hn_dvd_mb : n (k+1) ∣ m (k+1) * b := by
        rw [h_eq_mul]
        exact ⟨a, by ring⟩

      rw [mul_comm (m (k+1))] at hn_dvd_mb
      exact h_cop.symm.dvd_of_dvd_mul_right hn_dvd_mb
    have hb_eq_n : b = n (k+1) := Nat.dvd_antisymm hb_dvd_n hn_dvd_b

    have h1 : 2*m k + 1 = g k * m (k+1) := by
      rw [ha, ha_eq_m]
    have h2 : 2*n k + 1 = g k * n (k+1) := by
      rw [hb, hb_eq_n]
    exact And.intro h1 h2

  have hg_odd : ∀ k, ¬ 2 ∣ g k := by
    intro k
    have h_dvd_m : g k ∣ 2*m k + 1 := Nat.gcd_dvd_left _ _
    intro h2
    have h2_dvd_m : 2 ∣ 2*m k + 1 := Nat.dvd_trans h2 h_dvd_m
    have h_mod : (2*m k + 1) % 2 = 1 := by omega
    have h_mod_zero := Nat.mod_eq_zero_of_dvd h2_dvd_m
    omega

  by_cases h_init : m 0 > n 0
  ·
    have h_gt_all : ∀ k, m k > n k := by
      intro k
      induction' k with k IH
      · exact h_init
      · rcases h_gcd_eq_mul k with ⟨h_m_eq, h_n_eq⟩
        have h_ineq : 2*m k + 1 > 2*n k + 1 := by omega
        rw [h_m_eq, h_n_eq] at h_ineq
        have hg_pos : 0 < g k := by
          apply Nat.gcd_pos_of_pos_left (2*n k + 1)
          have hmk : 0 < m k := hm k
          omega
        exact (Nat.lt_of_mul_lt_mul_left h_ineq)

    let Δ (k : ℕ) : ℕ := m k - n k
    have hΔ_pos : ∀ k, 0 < Δ k := by
      intro k
      dsimp [Δ]
      have h := h_gt_all k
      omega
    have hΔ0_pos : 0 < Δ 0 := hΔ_pos 0

    have hΔ_recurrence : ∀ k, g k * Δ (k+1) = 2 * Δ k := by
      intro k
      rcases h_gcd_eq_mul k with ⟨h_m_eq, h_n_eq⟩
      have h_pos_mk : m k ≥ n k := Nat.le_of_lt (h_gt_all k)
      have h_pos_mk1 : m (k+1) ≥ n (k+1) := Nat.le_of_lt (h_gt_all (k+1))
      set x := Δ k with hx
      set y := Δ (k+1) with hy
      have hmk_eq : n k + x = m k := by
        rw [add_comm, hx]
        exact (Nat.sub_add_cancel h_pos_mk)
      have hmk1_eq : n (k+1) + y = m (k+1) := by
        rw [add_comm, hy]
        exact (Nat.sub_add_cancel h_pos_mk1)
      have h_sum_eq : g k * m (k+1) + 2*n k = g k * n (k+1) + 2*m k := by
        calc
          g k * m (k+1) + 2*n k = (2*m k + 1) + 2*n k := by rw [← h_m_eq]
          _ = 2*m k + 2*n k + 1 := by ring
          _ = (2*n k + 1) + 2*m k := by ring
          _ = g k * n (k+1) + 2*m k := by rw [← h_n_eq]
      rw [← hmk_eq, ← hmk1_eq] at h_sum_eq
      have h_cancel : g k * y = 2 * x := by
        have h_eq : (g k * n (k+1) + 2*n k) + g k * y = (g k * n (k+1) + 2*n k) + 2*x := by
          calc
            (g k * n (k+1) + 2*n k) + g k * y = g k * n (k+1) + g k * y + 2*n k := by ring
            _ = (g k * n (k+1) + g k * y) + 2*n k := by ring
            _ = g k * (n (k+1) + y) + 2*n k := by rw [mul_add]
            _ = g k * n (k+1) + 2*(n k + x) := by rw [h_sum_eq]
            _ = g k * n (k+1) + (2*n k + 2*x) := by ring
            _ = (g k * n (k+1) + 2*n k) + 2*x := by ring
        exact Nat.add_left_cancel h_eq
      rw [hx, hy]
      exact h_cancel

    let P (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, g i
    have hP_succ : ∀ k, P (k+1) = P k * g k := by
      intro k
      dsimp [P]
      rw [Finset.prod_range_succ]
    have hP_zero : P 0 = 1 := rfl

    have h_product : ∀ k, P k * Δ k = 2^k * Δ 0 := by
      intro k
      induction' k with k IH
      · simp [hP_zero, Δ]
      · rw [hP_succ]

        rw [mul_assoc, hΔ_recurrence k]

        calc
          P k * (2 * Δ k) = 2 * (P k * Δ k) := by ring
          _ = 2 * (2^k * Δ 0) := by rw [IH]
          _ = 2^(k+1) * Δ 0 := by ring

    have hP_odd : ∀ k, ¬ 2 ∣ P k := by
      intro k
      dsimp [P]
      induction' k with k IH
      · simp
      · rw [Finset.prod_range_succ]
        intro h2
        have h2_prime : Nat.Prime 2 := Nat.prime_two
        rcases h2_prime.dvd_mul.mp h2 with (h | h)
        · exact IH h
        · exact hg_odd k h

    have hP_coprime_pow2 : ∀ k, Nat.Coprime (P k) (2^k) := by
      intro k
      apply Nat.coprime_of_dvd
      intro p hp_prime hp_dvd_P
      intro hp_dvd_pow2
      have hp_dvd_2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp_dvd_pow2
      have hp_eq_2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp_dvd_2
      rw [hp_eq_2] at hp_dvd_P
      exact hP_odd k hp_dvd_P

    have hP_dvd_Δ0 : ∀ k, P k ∣ Δ 0 := by
      intro k
      have h_dvd_product : P k ∣ 2^k * Δ 0 := by
        rw [← h_product k]
        exact dvd_mul_right (P k) (Δ k)
      exact (hP_coprime_pow2 k).dvd_of_dvd_mul_left h_dvd_product

    have hP_mono : ∀ k, P k ≤ P (k+1) := by
      intro k
      rw [hP_succ]
      have hg_ge_one : 1 ≤ g k := by
        have hg_pos : 0 < g k := by
          apply Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
        omega
      simpa [mul_one] using Nat.mul_le_mul_left (P k) hg_ge_one

    have hP_le_Δ0 : ∀ k, P k ≤ Δ 0 := by
      intro k
      exact Nat.le_of_dvd hΔ0_pos (hP_dvd_Δ0 k)

    have hP_ge_pow : ∀ k, 2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k))) ≤ P k := by
      intro k
      induction' k with k IH
      · simp [P]
      · rw [Finset.range_add_one, Finset.filter_insert]
        have hg_ge_one : 1 ≤ g k := by
          have hg_pos : 0 < g k := Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
          omega
        by_cases hg : g k > 1
        · have hg_ge_two : 2 ≤ g k := by omega
          have h_not_mem : k ∉ Finset.filter (fun i => g i > 1) (Finset.range k) := by
            simp
          simp [hg, h_not_mem]
          rw [hP_succ]
          calc
            2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k)) + 1) =
                2 * 2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k))) := by rw [pow_succ, mul_comm]
            _ ≤ 2 * P k := Nat.mul_le_mul_left 2 IH
            _ ≤ g k * P k := Nat.mul_le_mul_right (P k) hg_ge_two
            _ = P k * g k := mul_comm _ _
        · have hg_eq_one : g k = 1 := by omega
          simp [hP_succ, hg_eq_one, IH]

    have h_finite : {k : ℕ | g k > 1}.Finite := by
      by_contra h_inf
      have h_inf' : Set.Infinite {k | g k > 1} := Set.not_finite.mp h_inf

      have h_many : ∀ N, ∃ (s : Finset ℕ), (∀ i ∈ s, g i > 1) ∧ s.card = N := by
        intro N
        induction' N with N IH
        · exact ⟨∅, by simp, rfl⟩
        · rcases IH with ⟨s, hs, hs_card⟩
          have h_not_subset : ¬ {k | g k > 1} ⊆ (s : Set ℕ) := by
            intro h_sub
            have h_fin_s : Set.Finite (s : Set ℕ) := Finset.finite_toSet _
            have h_fin_S : Set.Finite {k | g k > 1} := Set.Finite.subset h_fin_s h_sub
            exact h_inf' h_fin_S
          rcases Set.not_subset.mp h_not_subset with ⟨k, hk, hk_not⟩
          have hk_not_finset : k ∉ s := by
            intro h; apply hk_not; simpa using h
          refine ⟨insert k s, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with (rfl | hi)
            · simpa using hk
            · exact hs i hi
          · simp [hk_not_finset, hs_card]

      let N := Δ 0 + 1
      rcases h_many N with ⟨s, hs, hs_card⟩
      have hs_nonempty : s.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h_empty
        rw [h_empty] at hs_card
        dsimp [N] at hs_card
        omega
      let k := Finset.sup' s hs_nonempty id + 1
      have hk_s : ∀ i ∈ s, i < k := by
        intro i hi
        have hi_le_sup : i ≤ Finset.sup' s hs_nonempty id := Finset.le_sup' id hi
        omega
      have h_filter : s ⊆ Finset.filter (fun i => g i > 1) (Finset.range k) := by
        intro i hi
        simp [hk_s i hi, hs i hi]
      have h_card_le : N ≤ Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k)) := by
        rw [← hs_card]
        exact Finset.card_le_card h_filter
      have h_pow_le : 2 ^ N ≤ P k := by
        have h_pow_filter : 2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k))) ≤ P k := hP_ge_pow k
        have h_pow_N_le : 2 ^ N ≤ 2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k))) :=
          Nat.pow_le_pow_right (by omega) h_card_le
        exact le_trans h_pow_N_le h_pow_filter
      have hP_le_Δ0 : P k ≤ Δ 0 := hP_le_Δ0 k

      have h_ineq : Δ 0 < 2 ^ N := by
        have h := Nat.lt_pow_self (by omega : 1 < 2) (n := N)

        omega
      omega

    have h_goal : {k : ℕ | ¬ Nat.Coprime (2*m k + 1) (2*n k + 1)} = {k | g k > 1} := by
      ext k
      dsimp [g]
      have h_gcd_pos : 0 < Nat.gcd (2*m k + 1) (2*n k + 1) :=
        Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
      omega
    rw [h_goal]
    exact h_finite
  ·
    have h_init' : n 0 > m 0 := by omega

    have h_swapped : {k | ¬ Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite := by

      have h_lt_all : ∀ k, n k > m k := by
        intro k
        induction' k with k IH
        · exact h_init'
        · rcases h_gcd_eq_mul k with ⟨h_m_eq, h_n_eq⟩
          have h_ineq : 2*n k + 1 > 2*m k + 1 := by omega
          rw [h_n_eq, h_m_eq] at h_ineq
          have hg_pos : 0 < g k := by
            apply Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
          exact (Nat.lt_of_mul_lt_mul_left h_ineq)

      let Δ (k : ℕ) : ℕ := n k - m k
      have hΔ_pos : ∀ k,0 < Δ k := by
        intro k
        dsimp [Δ]
        have h := h_lt_all k
        omega
      have hΔ0_pos : 0 < Δ 0 := hΔ_pos 0

      have hΔ_recurrence : ∀ k, g k * Δ (k+1) = 2 * Δ k := by
        intro k
        rcases h_gcd_eq_mul k with ⟨h_m_eq, h_n_eq⟩
        have h_pos_nk : n k ≥ m k := Nat.le_of_lt (h_lt_all k)
        have h_pos_nk1 : n (k+1) ≥ m (k+1) := Nat.le_of_lt (h_lt_all (k+1))
        set x := Δ k with hx
        set y := Δ (k+1) with hy
        have hnk_eq : m k + x = n k := by
          rw [add_comm, hx]
          exact (Nat.sub_add_cancel h_pos_nk)
        have hnk1_eq : m (k+1) + y = n (k+1) := by
          rw [add_comm, hy]
          exact (Nat.sub_add_cancel h_pos_nk1)
        have h_sum_eq : g k * n (k+1) + 2*m k = g k * m (k+1) + 2*n k := by
          calc
            g k * n (k+1) + 2*m k = (2*n k + 1) + 2*m k := by rw [← h_n_eq]
            _ = 2*n k + 2*m k + 1 := by ring
            _ = (2*m k + 1) + 2*n k := by ring
            _ = g k * m (k+1) + 2*n k := by rw [← h_m_eq]
        rw [← hnk_eq, ← hnk1_eq] at h_sum_eq
        have h_cancel : g k * y = 2 * x := by
          have h_eq : (g k * m (k+1) + 2*m k) + g k * y = (g k * m (k+1) + 2*m k) + 2*x := by
            calc
              (g k * m (k+1) + 2*m k) + g k * y = g k * m (k+1) + g k * y + 2*m k := by ring
              _ = (g k * m (k+1) + g k * y) + 2*m k := by ring
              _ = g k * (m (k+1) + y) + 2*m k := by rw [mul_add]
              _ = g k * m (k+1) + 2*(m k + x) := by rw [h_sum_eq]
              _ = g k * m (k+1) + (2*m k + 2*x) := by ring
              _ = (g k * m (k+1) + 2*m k) + 2*x := by ring
          exact Nat.add_left_cancel h_eq
        rw [hx, hy]
        exact h_cancel

      let P (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, g i
      have hP_succ : ∀ k, P (k+1) = P k * g k := by
        intro k
        dsimp [P]
        rw [Finset.prod_range_succ]
      have hP_zero : P 0 = 1 := rfl

      have h_product : ∀ k, P k * Δ k = 2^k * Δ 0 := by
        intro k
        induction' k with k IH
        · simp [hP_zero, Δ]
        · rw [hP_succ]

          rw [mul_assoc, hΔ_recurrence k]

          calc
            P k * (2 * Δ k) = 2 * (P k * Δ k) := by ring
            _ = 2 * (2^k * Δ 0) := by rw [IH]
            _ = 2^(k+1) * Δ 0 := by ring

      have hP_odd : ∀ k, ¬ 2 ∣ P k := by
        intro k
        dsimp [P]
        induction' k with k IH
        · simp
        · rw [Finset.prod_range_succ]
          intro h2
          have h2_prime : Nat.Prime 2 := Nat.prime_two
          rcases h2_prime.dvd_mul.mp h2 with (h | h)
          · exact IH h
          · exact hg_odd k h

      have hP_coprime_pow2 : ∀ k, Nat.Coprime (P k) (2^k) := by
        intro k
        apply Nat.coprime_of_dvd
        intro p hp_prime hp_dvd_P
        intro hp_dvd_pow2
        have hp_dvd_2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp_dvd_pow2
        have hp_eq_2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp_dvd_2
        rw [hp_eq_2] at hp_dvd_P
        exact hP_odd k hp_dvd_P

      have hP_dvd_Δ0 : ∀ k, P k ∣ Δ 0 := by
        intro k
        have h_dvd_product : P k ∣ 2^k * Δ 0 := by
          rw [← h_product k]
          exact dvd_mul_right (P k) (Δ k)
        exact (hP_coprime_pow2 k).dvd_of_dvd_mul_left h_dvd_product

      have hP_mono : ∀ k, P k ≤ P (k+1) := by
        intro k
        rw [hP_succ]
        have hg_ge_one : 1 ≤ g k := by
          have hg_pos : 0 < g k := by
            apply Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
          omega
        simpa [mul_one] using Nat.mul_le_mul_left (P k) hg_ge_one

      have hP_le_Δ0 : ∀ k, P k ≤ Δ 0 := by
        intro k
        exact Nat.le_of_dvd hΔ0_pos (hP_dvd_Δ0 k)

      have hP_ge_pow : ∀ k, 2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k))) ≤ P k := by
        intro k
        induction' k with k IH
        · simp [P]
        · rw [Finset.range_add_one, Finset.filter_insert]
          have hg_ge_one : 1 ≤ g k := by
            have hg_pos : 0 < g k := Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
            omega
          by_cases hg : g k > 1
          · have hg_ge_two : 2 ≤ g k := by omega
            have h_not_mem : k ∉ Finset.filter (fun i => g i > 1) (Finset.range k) := by
              simp
            simp [hg, h_not_mem]
            rw [hP_succ]
            calc
              2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k)) + 1) =
                  2 * 2 ^ (Finset.card (Finset.filter (fun i => g i >1) (Finset.range k))) := by rw [pow_succ, mul_comm]
              _ ≤ 2 * P k := Nat.mul_le_mul_left 2 IH
              _ ≤ g k * P k := Nat.mul_le_mul_right (P k) hg_ge_two
              _ = P k * g k := mul_comm _ _
          · have hg_eq_one : g k = 1 := by omega
            simp [hP_succ, hg_eq_one, IH]

      have h_finite : {k : ℕ | g k > 1}.Finite := by
        by_contra h_inf
        have h_inf' : Set.Infinite {k | g k > 1} := Set.not_finite.mp h_inf
        have h_many : ∀ N, ∃ (s : Finset ℕ), (∀ i ∈ s, g i > 1) ∧ s.card = N := by
          intro N
          induction' N with N IH
          · exact ⟨∅, by simp, rfl⟩
          · rcases IH with ⟨s, hs, hs_card⟩
            have h_not_subset : ¬ {k | g k > 1} ⊆ (s : Set ℕ) := by
              intro h_sub
              have h_fin_s : Set.Finite (s : Set ℕ) := Finset.finite_toSet _
              have h_fin_S : Set.Finite {k | g k > 1} := Set.Finite.subset h_fin_s h_sub
              exact h_inf' h_fin_S
            rcases Set.not_subset.mp h_not_subset with ⟨k', hk', hk'_not⟩
            have hk'_not_finset : k' ∉ s := by
              intro h; apply hk'_not; simpa using h
            refine ⟨insert k' s, ?_, ?_⟩
            · intro i hi
              rcases Finset.mem_insert.mp hi with (rfl | hi)
              · simpa using hk'
              · exact hs i hi
            · simp [hk'_not_finset, hs_card]
        let N := Δ 0 + 1
        rcases h_many N with ⟨s, hs, hs_card⟩
        have hs_nonempty : s.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h_empty
          rw [h_empty] at hs_card
          dsimp [N] at hs_card
          omega
        let k := Finset.sup' s hs_nonempty id + 1
        have hk_s : ∀ i ∈ s, i < k := by
          intro i hi
          have hi_le_sup : i ≤ Finset.sup' s hs_nonempty id := Finset.le_sup' id hi
          omega
        have h_filter : s ⊆ Finset.filter (fun i => g i > 1) (Finset.range k) := by
          intro i hi
          simp [hk_s i hi, hs i hi]
        have h_card_le : N ≤ Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k)) := by
          rw [← hs_card]
          exact Finset.card_le_card h_filter
        have h_pow_le : 2 ^ N ≤ P k := by
          have h_pow_filter : 2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k))) ≤ P k := hP_ge_pow k
          have h_pow_N_le : 2 ^ N ≤ 2 ^ (Finset.card (Finset.filter (fun i => g i > 1) (Finset.range k))) :=
            Nat.pow_le_pow_right (by omega) h_card_le
          exact le_trans h_pow_N_le h_pow_filter
        have hP_le_Δ0 : P k ≤ Δ 0 := hP_le_Δ0 k
        have h_ineq : Δ 0 < 2 ^ N := by
          have h := Nat.lt_pow_self (by omega : 1 < 2) (n := N)
          omega
        omega
      have h_goal : {k : ℕ | ¬ Nat.Coprime (2*m k + 1) (2*n k + 1)} = {k | g k > 1} := by
        ext k
        dsimp [g]
        have h_gcd_pos : 0 < Nat.gcd (2*m k + 1) (2*n k + 1) :=
          Nat.gcd_pos_of_pos_left (2*n k + 1) (by omega)
        omega
      rw [h_goal]
      exact h_finite
    exact h_swapped