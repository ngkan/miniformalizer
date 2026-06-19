import Mathlib

theorem putnam_2025_a1
  (m n : ℕ → ℕ)
  (hm : ∀ k : ℕ, 0 < m k)
  (hn : ∀ k : ℕ, 0 < n k)
  (h_distinct : m 0 ≠ n 0)
  (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
  (h_recurrence : ∀ k : ℕ,
    (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
  {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite :=
by

  have h_coprime_mul_eq : ∀ (a b c d : ℕ), Nat.Coprime a b → a * d = b * c → 0 < a → 0 < b →
      c = a * (Nat.gcd c d) ∧ d = b * (Nat.gcd c d) := by
    intro a b c d h_cop h_eq ha hb
    have ha_dvd_c : a ∣ c := by
      have ha_dvd_bc : a ∣ b * c := by
        rw [← h_eq]
        exact dvd_mul_right a d
      exact h_cop.dvd_of_dvd_mul_left ha_dvd_bc
    have hb_dvd_d : b ∣ d := by
      have hb_dvd_ad : b ∣ a * d := by
        rw [h_eq]
        exact dvd_mul_right b c
      exact h_cop.symm.dvd_of_dvd_mul_left hb_dvd_ad
    rcases ha_dvd_c with ⟨t, ht⟩
    rcases hb_dvd_d with ⟨s, hs⟩
    have h_eq2 : a * b * s = a * b * t := by
      calc
        a * b * s = a * (b * s) := by ring
        _ = a * d := by rw [hs]
        _ = b * c := h_eq
        _ = b * (a * t) := by rw [ht]
        _ = a * b * t := by ring
    have hab_pos : 0 < a * b := mul_pos ha hb
    have hs_eq_t : s = t := by
      apply Nat.eq_of_mul_eq_mul_left hab_pos h_eq2
    rw [hs_eq_t] at hs

    have hgcd : t = Nat.gcd c d := by
      rw [ht, hs]
      rw [Nat.gcd_mul_right a t b]
      rw [h_cop.gcd_eq_one, one_mul]
    rw [hgcd] at ht hs
    exact ⟨ht, hs⟩

  have hpos_m : ∀ k, 0 < m k := hm
  have hpos_n : ∀ k, 0 < n k := hn

  have h_ne_all : ∀ k, m k ≠ n k := by
    intro k
    induction k with
    | zero => exact h_distinct
    | succ k ih =>
      intro heq
      have hrec := h_recurrence k
      have hleft : (m (k+1) : ℚ) / (n (k+1) : ℚ) = 1 := by
        rw [heq]
        have hpos : 0 < n (k+1) := hpos_n (k+1)
        field_simp [show (n (k+1) : ℚ) ≠ 0 from by exact_mod_cast hpos.ne.symm]
      have hright : (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1) = 1 := by
        rw [← hrec, hleft]
      have hpos_2n1 : 0 < 2 * n k + 1 := by
        have : 0 < n k := hpos_n k
        linarith
      field_simp [show (2 * (n k : ℚ) + 1) ≠ 0 from by exact_mod_cast hpos_2n1.ne.symm] at hright
      have h_eq_m_n : (m k : ℚ) = (n k : ℚ) := by linarith
      have h_eq_m_n_ℕ : m k = n k := by exact_mod_cast h_eq_m_n
      exact ih h_eq_m_n_ℕ

  have h_cross_ℤ : ∀ k, (m (k+1) : ℤ) * ((2 : ℤ) * (n k : ℤ) + 1) = (n (k+1) : ℤ) * ((2 : ℤ) * (m k : ℤ) + 1) := by
    intro k
    have h := h_recurrence k
    have hpos_nk1 : 0 < n (k+1) := hpos_n (k+1)
    have hpos_2n1 : 0 < 2 * n k + 1 := by
      have : 0 < n k := hpos_n k
      linarith
    field_simp [show (n (k+1) : ℚ) ≠ 0 from by exact_mod_cast hpos_nk1.ne.symm,
      show (2 * (n k : ℚ) + 1) ≠ 0 from by exact_mod_cast hpos_2n1.ne.symm] at h
    exact_mod_cast h

  set g := λ k => Nat.gcd (2 * m k + 1) (2 * n k + 1) with hg_def

  have h_mul_g : ∀ k, m (k+1) * g k = 2 * m k + 1 ∧ n (k+1) * g k = 2 * n k + 1 := by
    intro k
    have h_cop_k1 : Nat.Coprime (m (k+1)) (n (k+1)) := h_coprime (k+1) (by omega)
    have h_eq_ℕ : m (k+1) * (2 * n k + 1) = n (k+1) * (2 * m k + 1) := by exact_mod_cast h_cross_ℤ k
    have ha_pos : 0 < m (k+1) := hpos_m (k+1)
    have hb_pos : 0 < n (k+1) := hpos_n (k+1)
    rcases h_coprime_mul_eq (m (k+1)) (n (k+1)) (2 * m k + 1) (2 * n k + 1) h_cop_k1 h_eq_ℕ ha_pos hb_pos with ⟨h1, h2⟩
    constructor
    · rw [← h1, mul_comm]
    · rw [← h2, mul_comm]

  have h_diff_rel : ∀ k, ((m (k+1) : ℤ) - (n (k+1) : ℤ)) * (g k : ℤ) = 2 * ((m k : ℤ) - (n k : ℤ)) := by
    intro k
    rcases h_mul_g k with ⟨hmg, hng⟩
    have hmg_ℤ : (m (k+1) : ℤ) * (g k : ℤ) = (2 : ℤ) * (m k : ℤ) + 1 := by exact_mod_cast hmg
    have hng_ℤ : (n (k+1) : ℤ) * (g k : ℤ) = (2 : ℤ) * (n k : ℤ) + 1 := by exact_mod_cast hng
    linarith

  have h_g_odd : ∀ k, ¬ 2 ∣ g k := by
    intro k
    have hodd : ¬ 2 ∣ 2 * m k + 1 := by omega
    have hg_dvd : g k ∣ 2 * m k + 1 := Nat.gcd_dvd_left _ _
    intro h2
    apply hodd
    exact Nat.dvd_trans h2 hg_dvd

  set D := λ k : ℕ => (Int.natAbs ((m k : ℤ) - (n k : ℤ))) with hD_def

  have hD_pos : ∀ k, 0 < D k := by
    intro k
    have h_ne : m k ≠ n k := h_ne_all k
    have h_diff_ne_zero : (m k : ℤ) - (n k : ℤ) ≠ 0 := by
      intro hzero
      apply h_ne
      exact_mod_cast (sub_eq_zero.mp hzero)
    exact Int.natAbs_pos.mpr h_diff_ne_zero

  have h_D_nat_rel : ∀ k, D (k+1) * g k = 2 * D k := by
    intro k
    have h := h_diff_rel k
    apply_fun Int.natAbs at h
    simpa [hD_def, Int.natAbs_mul, Int.natAbs_natCast] using h

  set v := λ k : ℕ => padicValNat 2 (D k) with hv_def

  have h_v_recurrence : ∀ k, v (k+1) = 1 + v k := by
    intro k
    have h_eq := h_D_nat_rel k

    have h_pad_val := congrArg (padicValNat 2) h_eq
    have hD_pos' : ∀ k, D k ≠ 0 := λ k => (hD_pos k).ne.symm
    have h2_pos' : (2 : ℕ) ≠ 0 := by omega
    have hg_pos' : ∀ k, g k ≠ 0 := by
      intro k
      have hg_pos : 0 < g k := Nat.gcd_pos_of_pos_left (2 * n k + 1) (by omega : 0 < 2 * m k + 1)
      exact hg_pos.ne.symm
    rw [padicValNat.mul (p := 2) (hD_pos' (k+1)) (hg_pos' k),
      padicValNat.mul (p := 2) h2_pos' (hD_pos' k)] at h_pad_val

    rw [padicValNat.self (by omega : 1 < 2),
      padicValNat.eq_zero_of_not_dvd (h_g_odd k)] at h_pad_val

    rw [add_zero] at h_pad_val

    exact h_pad_val

  have h_dvd_pow : ∀ k, 2 ^ v k ∣ D k := by
    intro k
    rw [hv_def]
    exact pow_padicValNat_dvd (p := 2) (n := D k)

  set b := λ k : ℕ => D k / (2 ^ v k) with hb_def

  have h_D_eq : ∀ k, D k = 2 ^ v k * b k := by
    intro k
    rw [hb_def]
    calc
      D k = (D k / 2 ^ v k) * 2 ^ v k := by rw [Nat.div_mul_cancel (h_dvd_pow k)]
      _ = 2 ^ v k * (D k / 2 ^ v k) := by ring

  have h_b_pos : ∀ k, 0 < b k := by
    intro k
    have h_eq := h_D_eq k
    have hpos_D := hD_pos k
    by_contra! hle

    have hzero : b k = 0 := by omega
    rw [hzero, mul_zero] at h_eq
    exact hpos_D.ne.symm h_eq

  have h_b_odd : ∀ k, ¬ 2 ∣ b k := by
    intro k
    intro h2
    have h_dvd' : 2 ^ v k * 2 ∣ D k := by
      rw [h_D_eq k]
      apply Nat.mul_dvd_mul_left (2 ^ v k) h2
    have h_pow_dvd : 2 ^ (v k + 1) ∣ D k := by
      rw [pow_succ]
      exact h_dvd'
    have h_not_dvd : ¬ 2 ^ (v k + 1) ∣ D k := by
      rw [padicValNat_dvd_iff (v k + 1) (D k)]

      have hv_def_k : v k = padicValNat 2 (D k) := by rw [hv_def]
      rw [← hv_def_k]
      intro h
      rcases h with (hzero | hineq)
      · exact (hD_pos k).ne.symm hzero
      · omega
    exact h_not_dvd h_pow_dvd

  have h_b_rel : ∀ k, b (k+1) * g k = b k := by
    intro k
    have h_rel := h_D_nat_rel k
    have h_eq1 := h_D_eq (k+1)
    have h_eq0 := h_D_eq k
    have h_val := h_v_recurrence k
    rw [h_val] at h_eq1
    rw [pow_add 2 1, pow_one] at h_eq1

    rw [h_eq1, h_eq0] at h_rel

    have hpos : 0 < 2 * 2 ^ v k := by
      apply mul_pos (by omega) (pow_pos (by omega) _)
    have h_eq2 : (2 * 2 ^ v k) * (b (k+1) * g k) = (2 * 2 ^ v k) * b k := by
      calc
        (2 * 2 ^ v k) * (b (k+1) * g k) = ((2 * 2 ^ v k) * b (k+1)) * g k := by ring
        _ = 2 * (2 ^ v k * b k) := h_rel
        _ = (2 * 2 ^ v k) * b k := by ring
    exact Nat.eq_of_mul_eq_mul_left hpos h_eq2

  have h_b_noninc : ∀ k, b (k+1) ≤ b k := by
    intro k
    have h_rel := h_b_rel k
    have hg_pos : 0 < g k := Nat.gcd_pos_of_pos_left (2 * n k + 1) (by omega : 0 < 2 * m k + 1)
    have hg_ge1 : 1 ≤ g k := by omega
    have h_mul_ineq : b (k+1) * 1 ≤ b (k+1) * g k := Nat.mul_le_mul_left (b (k+1)) hg_ge1
    rw [mul_one] at h_mul_ineq
    rw [h_rel] at h_mul_ineq
    exact h_mul_ineq

  have h_b_strict_decr : ∀ k, 1 < g k → b (k+1) < b k := by
    intro k hg_gt1
    have h_rel := h_b_rel k
    have hpos_bk1 : 0 < b (k+1) := h_b_pos (k+1)
    have h_lt : b (k+1) * 1 < b (k+1) * g k :=
      Nat.mul_lt_mul_of_pos_left hg_gt1 hpos_bk1
    rw [mul_one] at h_lt
    rw [h_rel] at h_lt
    exact h_lt

  let T : ℕ → Finset ℕ := λ n => Finset.filter (λ k => 1 < g k) (Finset.range n)

  have h_card_bound : ∀ n, b n + (T n).card ≤ b 0 := by
    intro n
    induction' n with n ih
    · simp [T]
    · by_cases hg : 1 < g n
      · have h_card_eq : (T (n+1)).card = (T n).card + 1 := by
          dsimp [T]
          have h_range : Finset.range (n+1) = insert n (Finset.range n) := by
            ext i; simp; omega
          rw [h_range, Finset.filter_insert]
          simp [hg]
        rw [h_card_eq]
        have h_lt : b (n+1) < b n := h_b_strict_decr n hg

        have h_le : b (n+1) + 1 ≤ b n := by omega
        omega
      · have h_card_eq : (T (n+1)).card = (T n).card := by
          dsimp [T]
          have h_range : Finset.range (n+1) = insert n (Finset.range n) := by
            ext i; simp; omega
          rw [h_range, Finset.filter_insert]
          simp [hg]
        rw [h_card_eq]
        have h_noninc : b (n+1) ≤ b n := h_b_noninc n
        omega

  by_cases h_fin : Set.Finite {k | 1 < g k}
  ·

    have h_eq_set : {k | ¬ Nat.Coprime (2 * m k + 1) (2 * n k + 1)} = {k | 1 < g k} := by
      ext k
      dsimp [g, Nat.Coprime]
      have hgcd_pos : 0 < Nat.gcd (2 * m k + 1) (2 * n k + 1) :=
        Nat.gcd_pos_of_pos_left (2 * n k + 1) (by omega : 0 < 2 * m k + 1)
      constructor
      · intro hneq
        have hgcd_ne_one : Nat.gcd (2 * m k + 1) (2 * n k + 1) ≠ 1 := hneq

        have hpos : 1 ≤ Nat.gcd (2 * m k + 1) (2 * n k + 1) := by omega
        omega
      · intro hg_gt1

        omega
    rw [h_eq_set]
    exact h_fin
  ·
    have h_inf : Set.Infinite {k | 1 < g k} := h_fin

    have h_exists_finset : ∃ (F : Finset ℕ), F.card = b 0 + 1 ∧ ∀ x ∈ F, 1 < g x := by

      have h_lemma : ∀ (s : Set ℕ) (hs : s.Infinite) (m : ℕ), ∃ (F : Finset ℕ), F.card = m ∧ ∀ x ∈ F, x ∈ s := by
        intro s hs m
        induction' m with m ih
        · exact ⟨∅, Finset.card_empty, by simp⟩
        · rcases ih with ⟨S, hcard, hS⟩
          have h_nonempty : (s \ S).Nonempty := by
            by_contra! h_empty

            have h_sub : s ⊆ (S : Set ℕ) := by
              intro x hx
              by_contra! hxS
              have hx_mem : x ∈ s \ (S : Set ℕ) := ⟨hx, hxS⟩
              rw [h_empty] at hx_mem
              simp at hx_mem
            have h_fin_s : s.Finite := Finset.finite_toSet S |>.subset h_sub
            exact hs h_fin_s
          rcases h_nonempty with ⟨y, hy⟩

          have hy_finset : y ∉ S := by simpa using hy.2
          refine ⟨insert y S, ?_, ?_⟩
          · simp [hy_finset, hcard]
          · intro x hx
            rcases Finset.mem_insert.mp hx with (rfl | hxS)
            · exact hy.1
            · exact hS x hxS
      rcases h_lemma {k | 1 < g k} h_inf (b 0 + 1) with ⟨F, hcardF, hF⟩

      exact ⟨F, hcardF, λ x hx => hF x hx⟩
    rcases h_exists_finset with ⟨F, hcardF, hF⟩

    have hF_nonempty : F.Nonempty := by
      rw [← Finset.card_pos]
      rw [hcardF]
      omega
    let N := F.max' hF_nonempty + 1
    have hN : ∀ x ∈ F, x < N := by
      intro x hx
      exact Nat.lt_succ_of_le (Finset.le_max' F x hx)

    have h_sub : F ⊆ T N := by
      intro x hx
      dsimp [T]
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (hN x hx), hF x hx⟩

    have h_card_TN : b 0 + 1 ≤ (T N).card := by
      rw [← hcardF]
      exact Finset.card_le_card h_sub

    have h_bound := h_card_bound N

    have h_card_TN_le_b0 : (T N).card ≤ b 0 := by omega
    omega