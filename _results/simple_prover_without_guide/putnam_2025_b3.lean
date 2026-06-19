import Mathlib

open Finset

abbrev putnam_2025_b3_solution : Prop := True

private lemma exists_n_lt_k (k : ℕ) (hk : 1 < k) : ∃ n : ℕ, n < k ∧ 0 < n ∧ k ∣ (2025 ^ n - 15 ^ n) := by
  have hk_pos : 0 < k := by omega
  have hk_ne_zero : k ≠ 0 := by omega
  let a := padicValNat 3 k
  let b := padicValNat 5 k
  let d := 3 ^ a * 5 ^ b
  have hd_pos : 0 < d := by
    apply mul_pos
    · exact pow_pos (by norm_num) a
    · exact pow_pos (by norm_num) b
  have h3_dvd : 3 ^ a ∣ k := pow_padicValNat_dvd
  have h5_dvd : 5 ^ b ∣ k := pow_padicValNat_dvd
  have h_coprime_3_5 : Nat.Coprime (3 ^ a) (5 ^ b) := by
    have h_coprime_3_5_base : Nat.Coprime 3 5 := by norm_num
    exact (h_coprime_3_5_base.pow_left a).pow_right b
  have hd_dvd : d ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd h_coprime_3_5 h3_dvd h5_dvd
  let e := k / d
  have he_pos : 0 < e := by
    have h_le : d ≤ k := Nat.le_of_dvd hk_pos hd_dvd
    exact Nat.div_pos h_le hd_pos
  have hk_eq : e * d = k := Nat.div_mul_cancel hd_dvd
  have hp3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hpadic3_d : padicValNat 3 d = a := by
    dsimp [d]
    have hpos3 : 3 ^ a ≠ 0 := pow_ne_zero a (by norm_num)
    have hpos5 : 5 ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    rw [padicValNat.mul hpos3 hpos5]
    rw [padicValNat.prime_pow (n := a)]
    have h_not_dvd : ¬ 3 ∣ 5 ^ b := by
      intro h
      have h_dvd_5 : 3 ∣ 5 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h
      norm_num at h_dvd_5
    rw [padicValNat.eq_zero_of_not_dvd h_not_dvd]
    simp
  have hpadic5_d : padicValNat 5 d = b := by
    dsimp [d]
    have hpos3 : 3 ^ a ≠ 0 := pow_ne_zero a (by norm_num)
    have hpos5 : 5 ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    rw [padicValNat.mul hpos3 hpos5]
    rw [padicValNat.prime_pow (p := 5) (n := b)]
    have h_not_dvd : ¬ 5 ∣ 3 ^ a := by
      intro h
      have h_dvd_3 : 5 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h
      norm_num at h_dvd_3
    rw [padicValNat.eq_zero_of_not_dvd h_not_dvd]
    simp
  have hpadic3_k : padicValNat 3 k = a := rfl
  have hpadic5_k : padicValNat 5 k = b := rfl
  have hpadic3_e_mul_d : padicValNat 3 (e * d) = padicValNat 3 e + padicValNat 3 d :=
    padicValNat.mul he_pos.ne.symm hd_pos.ne.symm
  have hpadic3_e_zero : padicValNat 3 e = 0 := by
    have htemp := (hpadic3_e_mul_d).symm
    rw [hk_eq, hpadic3_k, hpadic3_d] at htemp
    omega
  have hpadic5_e_mul_d : padicValNat 5 (e * d) = padicValNat 5 e + padicValNat 5 d :=
    padicValNat.mul he_pos.ne.symm hd_pos.ne.symm
  have hpadic5_e_zero : padicValNat 5 e = 0 := by
    have htemp := (hpadic5_e_mul_d).symm
    rw [hk_eq, hpadic5_k, hpadic5_d] at htemp
    omega
  have h_not_dvd_3 : ¬ 3 ∣ e := by
    intro h_dvd
    have h_one_le : 1 ≤ padicValNat 3 e :=
      one_le_padicValNat_of_dvd he_pos.ne.symm h_dvd
    rw [hpadic3_e_zero] at h_one_le
    omega
  have h_not_dvd_5 : ¬ 5 ∣ e := by
    intro h_dvd
    have h_one_le : 1 ≤ padicValNat 5 e :=
      one_le_padicValNat_of_dvd he_pos.ne.symm h_dvd
    rw [hpadic5_e_zero] at h_one_le
    omega
  have h_coprime_e_3 : Nat.Coprime e 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr h_not_dvd_3).symm
  have h_coprime_e_5 : Nat.Coprime e 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr h_not_dvd_5).symm
  have h_coprime_15_e : Nat.Coprime 15 e := by
    have h3 : Nat.Coprime 3 e := h_coprime_e_3.symm
    have h5 : Nat.Coprime 5 e := h_coprime_e_5.symm
    simpa [show (15 : ℕ) = 3 * 5 by norm_num] using (Nat.Coprime.mul h3 h5)
  have h_coprime_e_15 : Nat.Coprime e 15 := h_coprime_15_e.symm
  have h_coprime_135_e : Nat.Coprime 135 e := by
    have h3 : Nat.Coprime 3 e := h_coprime_e_3.symm
    have h5 : Nat.Coprime 5 e := h_coprime_e_5.symm
    have h_coprime_3pow_e : Nat.Coprime (3 ^ 3) e := (Nat.Coprime.pow_left 3 h3)
    have h_coprime_135_e' : Nat.Coprime (3 ^ 3 * 5) e := Nat.Coprime.mul h_coprime_3pow_e h5
    simpa [show (135 : ℕ) = 3 ^ 3 * 5 by norm_num] using h_coprime_135_e'
  have h_coprime_d_e : Nat.Coprime d e := by
    have h3a_d : (3 ^ a).Coprime e :=
      (Nat.Coprime.pow_left a h_coprime_e_3.symm)
    have h5b_d : (5 ^ b).Coprime e :=
      (Nat.Coprime.pow_left b h_coprime_e_5.symm)

    dsimp [d]
    exact Nat.Coprime.mul h3a_d h5b_d
  have h_expr (n : ℕ) : 2025 ^ n - 15 ^ n = 15 ^ n * (135 ^ n - 1) := by
    calc
      2025 ^ n - 15 ^ n = ((15 : ℕ) * 135) ^ n - 15 ^ n := by norm_num
      _ = (15 ^ n * 135 ^ n) - 15 ^ n := by rw [mul_pow]
      _ = 15 ^ n * 135 ^ n - 15 ^ n * 1 := by simp
      _ = 15 ^ n * (135 ^ n - 1) := by rw [Nat.mul_sub_left_distrib]
  have h15n_dvd (n : ℕ) : 15 ^ n ∣ 2025 ^ n - 15 ^ n := by
    apply Nat.dvd_sub ?_ ?_
    ·
      have : 2025 ^ n = (15 * 135) ^ n := by norm_num
      rw [this, mul_pow]
      exact dvd_mul_right _ _
    ·
      rfl
  by_cases he_one : e = 1
  ·
    have h_k_d : k = d := by
      rw [he_one] at hk_eq
      rw [← hk_eq, one_mul]
    let n := max a b
    have ha_lt_3a : a < 3 ^ a := Nat.lt_pow_self (by norm_num : 1 < 3) (n := a)
    have hb_lt_5b : b < 5 ^ b := Nat.lt_pow_self (by norm_num : 1 < 5) (n := b)
    have hn_lt_d : n < d := by
      dsimp [n, d]
      rcases em (a ≤ b) with (h | h)
      ·
        have hmax_eq_b : max a b = b := max_eq_right h
        rw [hmax_eq_b]
        refine lt_of_lt_of_le hb_lt_5b ?_
        have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num : 0 < 3)
        calc
          5 ^ b = 1 * 5 ^ b := by simp
          _ ≤ 3 ^ a * 5 ^ b := Nat.mul_le_mul_right (5 ^ b) h1
      ·
        have hmax_eq_a : max a b = a := max_eq_left (by omega)
        rw [hmax_eq_a]
        refine lt_of_lt_of_le ha_lt_3a ?_
        have h1 : 1 ≤ 5 ^ b := Nat.one_le_pow _ _ (by norm_num : 0 < 5)
        calc
          3 ^ a = 3 ^ a * 1 := by simp
          _ ≤ 3 ^ a * 5 ^ b := Nat.mul_le_mul_left (3 ^ a) h1
    have hn_lt_k : n < k := by
      rw [h_k_d]
      exact hn_lt_d
    have hn_pos : 0 < n := by
      by_contra H
      push_neg at H
      have hmax0 : max a b = 0 := by omega
      have ha0 : a = 0 := by
        have : a ≤ max a b := le_max_left _ _
        omega
      have hb0 : b = 0 := by
        have : b ≤ max a b := le_max_right _ _
        omega
      have hd1 : d = 1 := by
        dsimp [d]; simp [ha0, hb0]
      have hk1 : k = 1 := by
        rw [h_k_d, hd1]
      omega
    have ha_le_n : a ≤ n := le_max_left _ _
    have hb_le_n : b ≤ n := le_max_right _ _
    have h3a_dvd_3n : 3 ^ a ∣ 3 ^ n := Nat.pow_dvd_pow 3 ha_le_n
    have h5b_dvd_5n : 5 ^ b ∣ 5 ^ n := Nat.pow_dvd_pow 5 hb_le_n
    have hd_dvd_15n : d ∣ 15 ^ n := by
      dsimp [d]
      have h := Nat.mul_dvd_mul h3a_dvd_3n h5b_dvd_5n
      rw [show (15 : ℕ) = 3*5 by norm_num, mul_pow]; exact h
    have h_d_dvd : d ∣ 2025 ^ n - 15 ^ n :=
      Nat.dvd_trans hd_dvd_15n (h15n_dvd n)
    have h_k_dvd : k ∣ 2025 ^ n - 15 ^ n := by
      rw [h_k_d]
      exact h_d_dvd
    exact ⟨n, hn_lt_k, hn_pos, h_k_dvd⟩
  ·
    have he_gt_one : 1 < e := by
      omega
    let φe := Nat.totient e
    have hφe_lt_e : φe < e := Nat.totient_lt e he_gt_one
    have hφe_pos : 0 < φe := by
      rw [Nat.totient_pos]
      omega
    let M := max a b
    by_cases hMzero : M = 0
    ·
      have hmax0 : max a b = 0 := hMzero
      have ha0 : a = 0 := by
        have ha_le_max : a ≤ max a b := le_max_left _ _
        omega
      have hb0 : b = 0 := by
        have hb_le_max : b ≤ max a b := le_max_right _ _
        omega
      have hd1 : d = 1 := by
        dsimp [d]; simp [ha0, hb0]
      let n := φe
      have hn_lt_k : n < k := by
        rw [← hk_eq, hd1, mul_one]
        exact hφe_lt_e
      have hn_pos : 0 < n := hφe_pos
      have ha_le_n : a ≤ n := by omega
      have hb_le_n : b ≤ n := by omega
      have h_dvd_135_n : e ∣ 135 ^ n - 1 := by
        have h_euler : 135 ^ φe ≡ 1 [MOD e] := Nat.ModEq.pow_totient h_coprime_135_e
        have h_135_n_mod : 135 ^ n ≡ 1 [MOD e] := by

          simpa [show n = φe from rfl] using h_euler

        have h_le : 1 ≤ 135 ^ n := Nat.one_le_pow n 135 (by norm_num : 0 < 135)
        have h_sub_mod : (135 ^ n - 1) ≡ 0 [MOD e] := by
          have := Nat.ModEq.sub h_le (le_refl 1) h_135_n_mod (Nat.ModEq.refl 1)
          simpa [Nat.sub_self] using this
        exact (Nat.modEq_zero_iff_dvd.mp h_sub_mod)
      have h_e_dvd_expr : e ∣ 2025 ^ n - 15 ^ n := by
        rw [h_expr n]
        exact dvd_mul_of_dvd_right h_dvd_135_n (15 ^ n)
      have h_k_dvd : k ∣ 2025 ^ n - 15 ^ n := by
        rw [hd1, mul_one] at hk_eq
        rw [← hk_eq]
        exact h_e_dvd_expr
      exact ⟨n, hn_lt_k, hn_pos, h_k_dvd⟩
    · have hMpos : 0 < M := Nat.zero_lt_of_ne_zero hMzero
      let n := M * φe
      have ha_lt_3a : a < 3 ^ a := Nat.lt_pow_self (by norm_num : 1 < 3) (n := a)
      have hb_lt_5b : b < 5 ^ b := Nat.lt_pow_self (by norm_num : 1 < 5) (n := b)
      have hM_lt_d : M < d := by
        dsimp [M, d]
        rcases em (a ≤ b) with (h | h)
        ·
          have hmax_eq_b : max a b = b := max_eq_right h
          rw [hmax_eq_b]
          refine lt_of_lt_of_le hb_lt_5b ?_
          have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num : 0 < 3)
          calc
            5 ^ b = 1 * 5 ^ b := by simp
            _ ≤ 3 ^ a * 5 ^ b := Nat.mul_le_mul_right (5 ^ b) h1
        ·
          have hmax_eq_a : max a b = a := max_eq_left (by omega)
          rw [hmax_eq_a]
          refine lt_of_lt_of_le ha_lt_3a ?_
          have h1 : 1 ≤ 5 ^ b := Nat.one_le_pow _ _ (by norm_num : 0 < 5)
          calc
            3 ^ a = 3 ^ a * 1 := by simp
            _ ≤ 3 ^ a * 5 ^ b := Nat.mul_le_mul_left (3 ^ a) h1
      have hn_lt_k : n < k := by
        rw [← hk_eq, mul_comm, show n = M * φe from rfl]
        have h1 : M * φe < d * φe := mul_lt_mul_of_pos_right hM_lt_d hφe_pos
        have h2 : d * φe < d * e := mul_lt_mul_of_pos_left hφe_lt_e hd_pos
        exact lt_trans h1 h2
      have hn_pos : 0 < n := mul_pos hMpos hφe_pos
      have hM_le_n : M ≤ n := by
        dsimp [n]
        have h1 : 1 ≤ φe := by omega
        calc
          M = M * 1 := by simp
          _ ≤ M * φe := Nat.mul_le_mul_left M h1
      have ha_le_n : a ≤ n := by
        have ha_le_M : a ≤ M := le_max_left _ _
        omega
      have hb_le_n : b ≤ n := by
        have hb_le_M : b ≤ M := le_max_right _ _
        omega
      have h3a_dvd_3n : 3 ^ a ∣ 3 ^ n := Nat.pow_dvd_pow 3 ha_le_n
      have h5b_dvd_5n : 5 ^ b ∣ 5 ^ n := Nat.pow_dvd_pow 5 hb_le_n
      have hd_dvd_15n : d ∣ 15 ^ n := by
        dsimp [d]

        have h := Nat.mul_dvd_mul h3a_dvd_3n h5b_dvd_5n

        rw [show (15 : ℕ) = 3*5 by norm_num, mul_pow]; exact h
      have h_d_dvd : d ∣ 2025 ^ n - 15 ^ n :=
        Nat.dvd_trans hd_dvd_15n (h15n_dvd n)
      have hφe_dvd_n : φe ∣ n := by
        dsimp [n]
        exact dvd_mul_left φe M
      have h_dvd_135_n : e ∣ 135 ^ n - 1 := by
        have h_euler : 135 ^ φe ≡ 1 [MOD e] := Nat.ModEq.pow_totient h_coprime_135_e
        have h_135_n_mod : 135 ^ n ≡ 1 [MOD e] := by
          obtain ⟨t, ht⟩ := hφe_dvd_n
          rw [ht, pow_mul]
          have htemp := Nat.ModEq.pow t h_euler
          simpa [one_pow] using htemp
        have h_le : 1 ≤ 135 ^ n := Nat.one_le_pow n 135 (by norm_num : 0 < 135)
        have h_sub_mod : (135 ^ n - 1) ≡ 0 [MOD e] := by
          have := Nat.ModEq.sub h_le (le_refl 1) h_135_n_mod (Nat.ModEq.refl 1)
          simpa [Nat.sub_self] using this
        exact (Nat.modEq_zero_iff_dvd.mp h_sub_mod)
      have h_e_dvd_expr : e ∣ 2025 ^ n - 15 ^ n := by
        rw [h_expr n]
        exact dvd_mul_of_dvd_right h_dvd_135_n (15 ^ n)
      have h_k_dvd : k ∣ 2025 ^ n - 15 ^ n := by
        rw [← hk_eq]

        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h_coprime_d_e.symm h_e_dvd_expr h_d_dvd
      exact ⟨n, hn_lt_k, hn_pos, h_k_dvd⟩

theorem putnam_2025_b3 :
    putnam_2025_b3_solution ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  constructor
  · intro _
    intro S hSne hSpos hSdiv
    have h_one_mem : 1 ∈ S := by
      obtain ⟨n, hn⟩ := hSne
      have hnpos : 0 < n := hSpos n hn
      have h1pos : 0 < 1 := by norm_num
      have h1_dvd : 1 ∣ 2025 ^ n - 15 ^ n := Nat.one_dvd _
      exact hSdiv n hn 1 h1pos h1_dvd
    have h_all : ∀ n, 0 < n → n ∈ S := by
      intro n
      induction' n using Nat.strong_induction_on with n ih
      intro hnpos
      by_cases hn1 : n = 1
      · subst n; exact h_one_mem
      · have hn_gt1 : 1 < n := by omega
        obtain ⟨m, hm_lt_n, hmpos, hm_div⟩ := exists_n_lt_k n hn_gt1
        have hm_mem : m ∈ S := ih m hm_lt_n hmpos
        exact hSdiv m hm_mem n hnpos hm_div
    apply Set.Subset.antisymm
    · intro n hn; exact hSpos n hn
    · intro n hn; exact h_all n hn
  · intro h
    exact trivial
