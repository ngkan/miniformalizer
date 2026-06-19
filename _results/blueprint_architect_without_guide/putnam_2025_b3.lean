import Mathlib
import Architect

open Finset
open Nat

@[blueprint (statement :=                                                                                                                                                 )]
abbrev putnam_2025_b3_solution : Prop := True

@[blueprint (statement :=                                                                       )]
def D (n : ℕ) : ℕ := 2025 ^ n - 15 ^ n

@[blueprint
  (statement :=                                                     )
  (proof :=                                                                                              )]
lemma D_pos {n : ℕ} (hn : 0 < n) : 0 < D n := by
  have hpow : 15 ^ n < 2025 ^ n := Nat.pow_lt_pow_left (by norm_num : 15 < 2025) hn.ne'
  have hsub : 0 < 2025 ^ n - 15 ^ n := Nat.sub_pos_of_lt hpow
  simpa [D]

@[blueprint
  (statement :=                                 )
  (proof :=                                       )]
lemma one_dvd_D (n : ℕ) : 1 ∣ D n :=
  Nat.one_dvd _

@[blueprint
  (statement :=                                                                       )
  (proof :=                                                                                                                          )]
lemma coprime_135_of_coprime_15 {x : ℕ} (h : Nat.Coprime x 15) : Nat.Coprime x 135 := by
  refine Nat.coprime_of_dvd ?_
  intro k hkprime hkx
  intro hk135
  have h135_eq : 135 = 15*9 := by decide
  rw [h135_eq] at hk135
  have hk15_or : k ∣ 15 ∨ k ∣ 9 := hkprime.dvd_mul.mp hk135
  rcases hk15_or with (hk15 | hk9)
  · have hcop : Nat.Coprime k 15 := Nat.Coprime.coprime_dvd_left hkx h
    have hk_eq_one : k = 1 := Nat.Coprime.eq_one_of_dvd hcop hk15
    exact hkprime.ne_one hk_eq_one
  · have h9_eq : 9 = 3*3 := by decide
    rw [h9_eq] at hk9
    have hk3 : k ∣ 3 := (hkprime.dvd_mul.mp hk9).elim id id
    have h15_eq : 15 = 3*5 := by decide
    have hk15' : k ∣ 15 := by
      rw [h15_eq]
      exact hk3.trans (Nat.dvd_mul_right 3 5)
    have hcop : Nat.Coprime k 15 := Nat.Coprime.coprime_dvd_left hkx h
    have hk_eq_one : k = 1 := Nat.Coprime.eq_one_of_dvd hcop hk15'
    exact hkprime.ne_one hk_eq_one

@[blueprint
  (statement :=                                                                                                        )
  (proof :=                                                                         )]
lemma dvd_totient_pow_sub_one {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) : m ∣ a ^ (Nat.totient m) - 1 := by
  have h_modEq : a ^ (Nat.totient m) ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop
  by_cases hle : 1 ≤ a ^ (Nat.totient m)
  · have h_int : (m : ℤ) ∣ (a ^ (Nat.totient m) : ℤ) - (1 : ℤ) := Nat.ModEq.dvd h_modEq.symm
    have h_cast : ((a ^ (Nat.totient m) - 1 : ℕ) : ℤ) = (a ^ (Nat.totient m) : ℤ) - (1 : ℤ) := Nat.cast_sub hle
    have h_int' : (m : ℤ) ∣ ((a ^ (Nat.totient m) - 1 : ℕ) : ℤ) := by
      simpa [h_cast] using h_int
    exact (Int.natCast_dvd_natCast.mp h_int')
  · have hlt : a ^ (Nat.totient m) < 1 := Nat.lt_of_not_ge hle
    have hzero : a ^ (Nat.totient m) = 0 := by omega
    rw [hzero]
    simp

@[blueprint
  (statement :=                                                                                                 )
  (proof :=                                                                                     )]
lemma factor_15 (m : ℕ) (hm : 0 < m) : ∃ (a b : ℕ) (m' : ℕ), m = 3^a * 5^b * m' ∧ Nat.Coprime m' 15 := by
  induction' m using Nat.strong_induction_on with m ih
  by_cases h3 : 3 ∣ m
  · rcases h3 with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra H
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos H
      have hzero : m = 0 := by
        calc
          m = 3 * k := hk
          _ = 3 * 0 := by rw [hk0]
          _ = 0 := by simp
      exact hm.ne' hzero
    have h_lt : 1 < 3 := by norm_num
    have hk_lt_m : k < m := by
      calc
        k = 1 * k := by simp
        _ < 3 * k := Nat.mul_lt_mul_of_pos_right h_lt hk_pos
        _ = m := hk.symm
    rcases ih k hk_lt_m hk_pos with ⟨a', b', m', h_eq, h_cop⟩
    refine ⟨a' + 1, b', m', ?_, h_cop⟩
    calc
      m = 3 * k := hk
      _ = 3 * (3 ^ a' * 5 ^ b' * m') := by rw [h_eq]
      _ = 3^(a'+1) * 5^b' * m' := by ring
  by_cases h5 : 5 ∣ m
  · rcases h5 with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra H
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos H
      have hzero : m = 0 := by
        calc
          m = 5 * k := hk
          _ = 5 * 0 := by rw [hk0]
          _ = 0 := by simp
      exact hm.ne' hzero
    have h_lt : 1 < 5 := by norm_num
    have hk_lt_m : k < m := by
      calc
        k = 1 * k := by simp
        _ < 5 * k := Nat.mul_lt_mul_of_pos_right h_lt hk_pos
        _ = m := hk.symm
    rcases ih k hk_lt_m hk_pos with ⟨a', b', m', h_eq, h_cop⟩
    refine ⟨a', b' + 1, m', ?_, h_cop⟩
    calc
      m = 5 * k := hk
      _ = 5 * (3 ^ a' * 5 ^ b' * m') := by rw [h_eq]
      _ = 3^a' * 5^(b'+1) * m' := by ring
  · refine ⟨0, 0, m, ?_, ?_⟩
    · simp
    · apply Nat.coprime_of_dvd
      intro k hprime hkm
      intro hk15
      have hk_eq_3_or_5 : k = 3 ∨ k = 5 := by
        have h15 : 15 = 3*5 := by norm_num
        rw [h15] at hk15
        have h := hprime.dvd_mul.mp hk15
        rcases h with (h | h)
        · have h_eq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp h
          left; exact h_eq
        · have h_eq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_five).mp h
          right; exact h_eq
      rcases hk_eq_3_or_5 with (rfl | rfl)
      · exact h3 hkm
      · exact h5 hkm

@[blueprint
  (statement :=                                                                                              )
  (proof :=

                                                           )]
lemma exists_lt_dvd {m : ℕ} (hm : 1 < m) : ∃ n, 0 < n ∧ n < m ∧ m ∣ D n := by
  have hm_pos : 0 < m := by omega
  obtain ⟨a, b, m', h_eq, h_cop⟩ := factor_15 m hm_pos
  have h_cop135 : Nat.Coprime m' 135 := coprime_135_of_coprime_15 h_cop
  by_cases hm'1 : m' = 1
  · set M := max a b with hM
    have hM_pos : 0 < M := by
      by_contra! H
      have ha0 : a = 0 := by
        have ha_le_M : a ≤ M := Nat.le_max_left a b
        omega
      have hb0 : b = 0 := by
        have hb_le_M : b ≤ M := Nat.le_max_right a b
        omega
      rw [ha0, hb0, hm'1] at h_eq
      simp at h_eq
      rw [h_eq] at hm
      exact Nat.lt_irrefl _ hm
    have hM_lt_m : M < m := by
      rw [h_eq, hm'1]
      simp
      have h3pos : 1 < 3 := by norm_num
      have h5pos : 1 < 5 := by norm_num
      have ha_lt : a < 3^a := Nat.lt_pow_self h3pos
      have hb_lt : b < 5^b := Nat.lt_pow_self h5pos
      have hmax_ltmax : M < max (3^a) (5^b) := max_lt_max ha_lt hb_lt
      have h3a_le_mul : 3^a ≤ 3^a * 5^b :=
        Nat.le_mul_of_pos_right (3^a) (pow_pos (by norm_num : 0 < 5) b)
      have h5b_le_mul : 5^b ≤ 3^a * 5^b :=
        Nat.le_mul_of_pos_left (5^b) (pow_pos (by norm_num : 0 < 3) a)
      have hmax_mul : max (3^a) (5^b) ≤ 3^a * 5^b := max_le h3a_le_mul h5b_le_mul
      exact lt_of_lt_of_le hmax_ltmax hmax_mul
    refine ⟨M, hM_pos, hM_lt_m, ?_⟩
    have ha_le_M : a ≤ M := Nat.le_max_left a b
    have hb_le_M : b ≤ M := Nat.le_max_right a b
    have h3a_dvd : 3^a ∣ 3^M := Nat.pow_dvd_pow 3 ha_le_M
    have h5b_dvd : 5^b ∣ 5^M := Nat.pow_dvd_pow 5 hb_le_M
    have h15M_eq : 15^M = 3^M * 5^M := by
      calc
        15^M = ((3:ℕ)*5)^M := by norm_num
        _ = 3^M * 5^M := by rw [Nat.mul_pow]
    have h15_dvd : 3^a * 5^b ∣ 15^M := by
      rw [h15M_eq]
      exact Nat.mul_dvd_mul h3a_dvd h5b_dvd
    have hD_eq_M : D M = 15^M * ((135:ℕ)^M - 1) := by
      dsimp [D]
      calc
        2025^M - 15^M = ((15:ℕ)*135)^M - 15^M := by norm_num
        _ = (15^M * 135^M) - 15^M := by rw [Nat.mul_pow]
        _ = 15^M * (135^M - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    rw [h_eq, hm'1]
    simp
    rw [hD_eq_M]
    simpa [mul_comm] using dvd_mul_of_dvd_right h15_dvd ((135:ℕ)^M - 1)
  · have hm'_pos : 0 < m' := by
      by_contra! H
      have hm'0 : m' = 0 := by omega
      have : Nat.Coprime 0 15 := by rwa [hm'0] at h_cop
      rw [Nat.coprime_zero_left] at this
      norm_num at this
    have hm'_gt1 : 1 < m' := by omega
    set t := Nat.totient m' with ht
    have h_t_pos : 0 < t := (Nat.totient_pos.mpr hm'_pos)
    have h_t_lt_m' : t < m' := Nat.totient_lt m' hm'_gt1
    have h_dvd_totient : m' ∣ 135 ^ t - 1 :=
      dvd_totient_pow_sub_one hm'_pos h_cop135.symm
    set M := max a b with hM
    by_cases hM0 : M = 0
    · have ha0 : a = 0 := by
        have ha_le_M : a ≤ M := Nat.le_max_left a b
        omega
      have hb0 : b = 0 := by
        have hb_le_M : b ≤ M := Nat.le_max_right a b
        omega
      rw [ha0, hb0] at h_eq
      simp at h_eq
      rw [h_eq]
      use t
      have hD_eq_t : D t = 15^t * ((135:ℕ)^t - 1) := by
        dsimp [D]
        calc
          2025^t - 15^t = ((15:ℕ)*135)^t - 15^t := by norm_num
          _ = (15^t * 135^t) - 15^t := by rw [Nat.mul_pow]
          _ = 15^t * (135^t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hD_eq_t]
      refine ⟨h_t_pos, h_t_lt_m', ?_⟩
      simpa [mul_comm] using dvd_mul_of_dvd_right h_dvd_totient (15^t)
    · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
      set n := t * M with hn
      have h_n_pos : 0 < n := mul_pos h_t_pos hM_pos
      have h_t_dvd_n : t ∣ n := by
        rw [hn]
        exact dvd_mul_right t M
      have hmax_lt : M < 3^a * 5^b := by
        have h3pos : 1 < 3 := by norm_num
        have h5pos : 1 < 5 := by norm_num
        have ha_lt : a < 3^a := Nat.lt_pow_self h3pos
        have hb_lt : b < 5^b := Nat.lt_pow_self h5pos
        have hmax_ltmax : M < max (3^a) (5^b) := max_lt_max ha_lt hb_lt
        have h3a_le_mul : 3^a ≤ 3^a * 5^b :=
          Nat.le_mul_of_pos_right (3^a) (pow_pos (by norm_num : 0 < 5) b)
        have h5b_le_mul : 5^b ≤ 3^a * 5^b :=
          Nat.le_mul_of_pos_left (5^b) (pow_pos (by norm_num : 0 < 3) a)
        have hmax_mul : max (3^a) (5^b) ≤ 3^a * 5^b := max_le h3a_le_mul h5b_le_mul
        exact lt_of_lt_of_le hmax_ltmax hmax_mul
      have h_n_lt_m : n < m := by
        rw [h_eq, hn]
        have h1 : t * M < m' * M := Nat.mul_lt_mul_of_pos_right h_t_lt_m' hM_pos
        have h2 : m' * M ≤ (3^a * 5^b) * m' := by
          have hM_le_prod : M ≤ 3^a * 5^b := Nat.le_of_lt hmax_lt
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            Nat.mul_le_mul_left m' hM_le_prod
        have h : t * M < (3^a * 5^b) * m' := lt_of_lt_of_le h1 h2
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      have ha_le_n : a ≤ n := by
        have ha_le_M : a ≤ M := Nat.le_max_left a b
        have hM_le_n : M ≤ n := by
          rw [hn]
          simpa [mul_comm] using Nat.le_mul_of_pos_right M h_t_pos
        exact le_trans ha_le_M hM_le_n
      have hb_le_n : b ≤ n := by
        have hb_le_M : b ≤ M := Nat.le_max_right a b
        have hM_le_n : M ≤ n := by
          rw [hn]
          simpa [mul_comm] using Nat.le_mul_of_pos_right M h_t_pos
        exact le_trans hb_le_M hM_le_n
      have h3a_dvd : 3^a ∣ 3^n := Nat.pow_dvd_pow 3 ha_le_n
      have h5b_dvd : 5^b ∣ 5^n := Nat.pow_dvd_pow 5 hb_le_n
      have h15n_eq : 15^n = 3^n * 5^n := by
        calc
          15^n = ((3:ℕ)*5)^n := by norm_num
          _ = 3^n * 5^n := by rw [Nat.mul_pow]
      have h15_dvd : 3^a * 5^b ∣ 15^n := by
        rw [h15n_eq]
        exact Nat.mul_dvd_mul h3a_dvd h5b_dvd
      have h135t_dvd_135n : 135^t - 1 ∣ 135^n - 1 :=
        Nat.pow_sub_one_dvd_pow_sub_one 135 h_t_dvd_n
      have h135_dvd : m' ∣ 135^n - 1 :=
        dvd_trans h_dvd_totient h135t_dvd_135n
      have hD_eq_n : D n = 15^n * ((135:ℕ)^n - 1) := by
        dsimp [D]
        calc
          2025^n - 15^n = ((15:ℕ)*135)^n - 15^n := by norm_num
          _ = (15^n * 135^n) - 15^n := by rw [Nat.mul_pow]
          _ = 15^n * (135^n - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      refine ⟨n, h_n_pos, h_n_lt_m, ?_⟩
      rw [h_eq, hD_eq_n]
      exact Nat.mul_dvd_mul h15_dvd h135_dvd

@[blueprint
  (statement :=                                                                   )
  (proof :=                                                                                         )]
lemma one_mem_S (S : Set ℕ) (hnon : S.Nonempty) (hdiv : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ D n → d ∈ S) : 1 ∈ S := by
  rcases hnon with ⟨a, ha⟩
  apply hdiv a ha 1 (by decide)
  exact one_dvd_D a

@[blueprint
  (statement :=                                                                                )
  (proof :=                                                                                                                                                                                   )]
lemma mem_of_pos (S : Set ℕ) (hnon : S.Nonempty) (hpos : ∀ n ∈ S, 0 < n) (hdiv : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ D n → d ∈ S) (m : ℕ) (hm : 0 < m) : m ∈ S := by
  induction' m using Nat.strong_induction_on with k IH
  by_cases hk1 : 1 < k
  · rcases exists_lt_dvd hk1 with ⟨n, hnpos, hnk, hkd⟩
    have hnS : n ∈ S := IH n hnk hnpos
    apply hdiv n hnS k hm
    exact hkd
  · have hk1' : k = 1 := by omega
    subst hk1'
    exact one_mem_S S hnon hdiv

@[blueprint
  (statement :=                                                                                                     )
  (proof :=                                                                                                                                                                                  )]
theorem putnam_2025_b3 :
    putnam_2025_b3_solution ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  refine ⟨?_, ?_⟩
  · intro hsol S hnon hpos hdiv
    have hDdiv : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ D n → d ∈ S := by
      intro n hn d hdpos hd
      apply hdiv n hn d hdpos
      simpa [D] using hd
    ext n; constructor
    · intro hnS; exact hpos n hnS
    · intro hnpos
      exact mem_of_pos S hnon hpos hDdiv n hnpos
  · intro h
    unfold putnam_2025_b3_solution
    trivial
