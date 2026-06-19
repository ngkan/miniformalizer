import Mathlib

open Finset

abbrev putnam_2025_b3_solution : Prop := True

open Nat

lemma lt_3_pow (a : ℕ) : a < 3 ^ a := by
  induction' a with a ih
  · norm_num
  · have hpos : 0 < 3 ^ a := pow_pos (by norm_num) a
    have hle : a.succ ≤ 3 ^ a.succ := by
      calc
        a.succ = a + 1 := rfl
        _ ≤ 3 ^ a + 1 := by omega
        _ ≤ 3 ^ a + 2 * 3 ^ a := by
          have : 1 ≤ 2 * 3 ^ a := by omega
          omega
        _ = 3 * 3 ^ a := by ring
        _ = 3 ^ a.succ := by simp [pow_succ, mul_comm]
    omega

lemma lt_5_pow (b : ℕ) : b < 5 ^ b := by
  induction' b with b ih
  · norm_num
  · have hpos : 0 < 5 ^ b := pow_pos (by norm_num) b
    have hle : b.succ ≤ 5 ^ b.succ := by
      calc
        b.succ = b + 1 := rfl
        _ ≤ 5 ^ b + 1 := by omega
        _ ≤ 5 ^ b + 4 * 5 ^ b := by
          have : 1 ≤ 4 * 5 ^ b := by omega
          omega
        _ = 5 * 5 ^ b := by ring
        _ = 5 ^ b.succ := by simp [pow_succ, mul_comm]
    omega

lemma mul_ge_add {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by
  by_cases hxy : x ≤ y
  · calc
      x + y ≤ y + y := by omega
      _ = 2 * y := by ring
      _ ≤ x * y := Nat.mul_le_mul_right y hx
  · have hyx : y ≤ x := by omega
    calc
      x + y ≤ x + x := by omega
      _ = 2 * x := by ring
      _ ≤ y * x := Nat.mul_le_mul_right x hy
      _ = x * y := by ring

lemma add_lt_mul_pow (a b : ℕ) : a + b < 3 ^ a * 5 ^ b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [lt_5_pow b]
  by_cases hb0 : b = 0
  · subst hb0; simp [lt_3_pow a]
  have hapos : 1 ≤ a := by omega
  have hbpos : 1 ≤ b := by omega
  have h3a_ge2 : 2 ≤ 3 ^ a := by
    calc
      2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) hapos
  have h5b_ge2 : 2 ≤ 5 ^ b := by
    calc
      2 ≤ 5 ^ 1 := by norm_num
      _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) hbpos
  have hsum_pow : 3 ^ a + 5 ^ b ≤ 3 ^ a * 5 ^ b :=
    mul_ge_add h3a_ge2 h5b_ge2
  have ha_lt : a < 3 ^ a := lt_3_pow a
  have hb_lt : b < 5 ^ b := lt_5_pow b
  have hlt_sum : a + b < 3 ^ a + 5 ^ b := by
    omega
  omega

lemma dvd_of_modEq_one {a n : ℕ} (h : a ≡ 1 [MOD n]) (ha : 1 ≤ a) : n ∣ a - 1 := by
  have hmod : a % n = 1 % n := h
  by_cases hn0 : n = 0
  · subst hn0
    have ha1 : a = 1 := by
      simpa [Nat.mod_zero] using hmod
    subst ha1; simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hdiv := Nat.mod_add_div a n
  rw [hmod] at hdiv
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod] at hdiv
    have hsub : a - 1 = n * (a / n) := by omega
    rw [hsub]
    exact ⟨a / n, rfl⟩

lemma coprime_of_not_dvd_prime {p n : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ n) : Nat.Coprime p n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hgcd_dvd : Nat.gcd p n ∣ p := Nat.gcd_dvd_left _ _
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd p n) hgcd_dvd with (h1 | hp')
  · rw [h1]
  · have hpn : p ∣ n := by
      rw [← hp']
      exact Nat.gcd_dvd_right _ _
    exact absurd hpn h

lemma coprime_135_of_coprime_3_5 {c : ℕ} (hc3 : Nat.Coprime c 3) (hc5 : Nat.Coprime c 5) : Nat.Coprime c 135 := by
  have h135 : 135 = 3^3 * 5 := by norm_num
  rw [h135]
  have hc3_pow : Nat.Coprime c (3^3) := Nat.Coprime.pow_right 3 hc3
  have hc5_pow : Nat.Coprime c 5 := hc5
  have h_mul : (3^3 * 5).Coprime c := Nat.Coprime.mul hc3_pow.symm hc5_pow.symm
  exact h_mul.symm

lemma padicValNat_dvd_self (p n : ℕ) [Fact (Nat.Prime p)] (hn : n ≠ 0) : p ^ padicValNat p n ∣ n := by
  rw [padicValNat_dvd_iff]
  right; rfl

lemma padicValNat_not_dvd_succ (p n : ℕ) [Fact (Nat.Prime p)] (hn : n ≠ 0) : ¬ p ^ (padicValNat p n + 1) ∣ n := by
  rw [padicValNat_dvd_iff]
  intro h
  cases h with
  | inl hn0 => exact hn hn0
  | inr hle =>
    have : padicValNat p n + 1 ≤ padicValNat p n := hle
    omega

theorem putnam_2025_b3 :
    putnam_2025_b3_solution ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  constructor
  · intro h
    intro S hSnonempty hSpos hSdiv
    ext n
    constructor
    · intro hnS
      exact hSpos n hnS
    · intro hnpos

      have h1 : 1 ∈ S := by
        rcases hSnonempty with ⟨a, ha⟩
        apply hSdiv a ha 1 (by norm_num)
        exact Nat.one_dvd _

      have hall : ∀ n, 0 < n → n ∈ S := by
        intro k
        refine Nat.strong_induction_on k ?_
        intro m ih hmpos

        by_cases hm1 : m = 1
        · subst hm1; exact h1

        have h3prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        have h5prime : Fact (Nat.Prime 5) := ⟨by norm_num⟩
        let a := padicValNat 3 m
        let b := padicValNat 5 m
        have ha_dvd : 3 ^ a ∣ m := padicValNat_dvd_self 3 m hmpos.ne'
        have hb_dvd : 5 ^ b ∣ m := padicValNat_dvd_self 5 m hmpos.ne'
        have ha_not_dvd : ¬ 3 ^ (a + 1) ∣ m := padicValNat_not_dvd_succ 3 m hmpos.ne'
        have hb_not_dvd : ¬ 5 ^ (b + 1) ∣ m := padicValNat_not_dvd_succ 5 m hmpos.ne'
        have h_coprime_3_5 : Nat.Coprime (3 ^ a) (5 ^ b) := by
          have h33 : Nat.Prime 3 := by norm_num
          have h55 : Nat.Prime 5 := by norm_num
          have h33_5 : Nat.Coprime 3 5 := by
            rw [Nat.coprime_primes h33 h55]
            norm_num
          exact Nat.Coprime.pow a b h33_5
        set d := 3 ^ a * 5 ^ b with hd_def
        have hd_dvd : d ∣ m :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd h_coprime_3_5 ha_dvd hb_dvd
        set c := m / d with hc_def
        have hm_eq : m = d * c := by
          dsimp [c]
          exact (Nat.mul_div_cancel' hd_dvd).symm
        have hc_not_dvd_3 : ¬ 3 ∣ c := by
          intro hc3
          have h3a_dvd_d : 3 ^ a ∣ d := by
            rw [hd_def]
            exact ⟨5 ^ b, by ring⟩
          have h_mul : 3 ^ a * 3 ∣ d * c := by
            apply mul_dvd_mul h3a_dvd_d hc3
          have h_pow_succ : 3 ^ a * 3 = 3 ^ (a + 1) := by ring
          rw [h_pow_succ] at h_mul
          rw [← hm_eq] at h_mul
          exact ha_not_dvd h_mul
        have hc_not_dvd_5 : ¬ 5 ∣ c := by
          intro hc5
          have h5b_dvd_d : 5 ^ b ∣ d := by
            rw [hd_def]
            exact ⟨3 ^ a, by ring⟩
          have h_mul : 5 ^ b *5 ∣ d * c := by
            apply mul_dvd_mul h5b_dvd_d hc5
          have h_pow_succ : 5 ^ b *5 = 5 ^ (b + 1) := by ring
          rw [h_pow_succ] at h_mul
          rw [← hm_eq] at h_mul
          exact hb_not_dvd h_mul
        have hc_coprime_3 : Nat.Coprime c 3 :=
          (coprime_of_not_dvd_prime (by norm_num : Nat.Prime 3) hc_not_dvd_3).symm
        have hc_coprime_5 : Nat.Coprime c 5 :=
          (coprime_of_not_dvd_prime (by norm_num : Nat.Prime 5) hc_not_dvd_5).symm
        have hc_coprime_135 : Nat.Coprime c 135 :=
          coprime_135_of_coprime_3_5 hc_coprime_3 hc_coprime_5

        by_cases h_sum_zero : a + b = 0
        ·
          have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          have hd1 : d = 1 := by
            simp [a, b, d, ha0, hb0]
          have hm_eq_c : m = c := by
            rw [hm_eq, hd1, one_mul]
          by_cases hc1 : c = 1
          · rw [hm_eq_c, hc1]; exact h1
          have hc_gt1 : 1 < c := by omega
          set k := Nat.totient c with hk_def
          have hkpos : 0 < k := by
            have : 0 < c := by omega
            simpa [hk_def] using (Nat.totient_pos.mpr this)
          have hkltc : k < c := Nat.totient_lt c hc_gt1
          have heuler : 135 ^ k ≡ 1 [MOD c] :=
            Nat.ModEq.pow_totient (hc_coprime_135.symm)
          have hc_dvd_135k_sub1 : c ∣ 135 ^ k - 1 := by
            apply dvd_of_modEq_one heuler
            have : 0 < 135 ^ k := pow_pos (by norm_num) k
            omega

          have h2025_eq : 2025 ^ k - 15 ^ k = 15 ^ k * (135 ^ k - 1) := by
            calc
              2025 ^ k - 15 ^ k = ((15 : ℕ) * 135) ^ k - 15 ^ k := by norm_num
              _ = (15 ^ k * 135 ^ k) - 15 ^ k := by rw [mul_pow]
              _ = 15 ^ k * (135 ^ k - 1) := by
                rw [Nat.mul_sub_left_distrib, Nat.mul_one]

          have hc_dvd_prod : c ∣ 15 ^ k * (135 ^ k - 1) :=
            dvd_mul_of_dvd_right hc_dvd_135k_sub1 (15 ^ k)

          have hk_mem : k ∈ S := by
            refine (ih k ?_) hkpos

            rw [hm_eq_c]
            exact hkltc

          rw [hm_eq_c]
          apply hSdiv k hk_mem c (by

            rw [← hm_eq_c]
            exact hmpos)

          simpa [h2025_eq] using hc_dvd_prod
        ·
          by_cases hc1 : c = 1
          ·
            have hm_size_pos : 0 < a+b := by omega
            have hm_size_lt_m : a+b < m := by

              rw [hm_eq, hc1, mul_one]
              exact add_lt_mul_pow a b

            have h_dvd_15 : d ∣ 15 ^ (a+b) := by
              have ha_le : a ≤ a+b := by omega
              have hb_le : b ≤ a+b := by omega
              have h3a_dvd : 3 ^ a ∣ 3 ^ (a+b) := pow_dvd_pow 3 ha_le
              have h5b_dvd : 5 ^ b ∣ 5 ^ (a+b) := pow_dvd_pow 5 hb_le
              rw [hd_def]

              rw [show (15 : ℕ) = 3*5 by norm_num, mul_pow]
              apply mul_dvd_mul h3a_dvd h5b_dvd

            have h_dvd_2025_sub_15 : m ∣ 2025 ^ (a+b) - 15 ^ (a+b) := by
              rw [hm_eq, hc1, mul_one]
              have h2025_eq : 2025 ^ (a+b) - 15 ^ (a+b) = 15 ^ (a+b) * (135 ^ (a+b) - 1) := by
                calc
                  2025 ^ (a+b) - 15 ^ (a+b) = ((15 : ℕ) * 135) ^ (a+b) - 15 ^ (a+b) := by norm_num
                  _ = (15 ^ (a+b) * 135 ^ (a+b)) - 15 ^ (a+b) := by rw [mul_pow]
                  _ = 15 ^ (a+b) * (135 ^ (a+b) - 1) := by
                    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              rw [h2025_eq]

              apply dvd_mul_of_dvd_left h_dvd_15

            have h_a_plus_b_mem : a+b ∈ S := by
              exact (ih (a+b) hm_size_lt_m) hm_size_pos

            apply hSdiv (a+b) h_a_plus_b_mem m (by omega)
            exact h_dvd_2025_sub_15
          ·
            have hcpos : 0 < c := by
              have hdpos : 0 < d := by
                rw [hd_def]
                apply mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)
              have hd_le_m : d ≤ m := Nat.le_of_dvd hmpos hd_dvd
              rw [hc_def]
              exact Nat.div_pos hd_le_m hdpos
            have hc_gt1 : 1 < c := by omega
            set k := Nat.totient c with hk_def
            have hkpos : 0 < k := by
              simpa [hk_def] using (Nat.totient_pos.mpr hcpos)
            have hkltc : k < c := Nat.totient_lt c hc_gt1
            have heuler : 135 ^ k ≡ 1 [MOD c] :=
              Nat.ModEq.pow_totient (hc_coprime_135.symm)
            have hc_dvd_135k_sub1 : c ∣ 135 ^ k - 1 := by
              apply dvd_of_modEq_one heuler
              have : 0 < 135 ^ k := pow_pos (by norm_num) k
              omega
            set m0 := (a+b)*k with hm0_def
            have hm0pos : 0 < m0 := by
              rw [hm0_def]
              have ha_plus_b_pos : 0 < a+b := by omega
              exact mul_pos ha_plus_b_pos hkpos
            have hm0_lt_m : m0 < m := by
              rw [hm0_def, hm_eq]
              have hlt' : a+b < d := by
                rw [hd_def]; exact add_lt_mul_pow a b
              have hpos_d : 0 < d := by
                rw [hd_def]
                exact mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)
              have h1 : (a+b)*k < d*k :=
                Nat.mul_lt_mul_of_pos_right hlt' hkpos
              have h2 : d*k < d*c :=
                Nat.mul_lt_mul_of_pos_left hkltc hpos_d
              exact lt_trans h1 h2

            have h_dvd_15 : d ∣ 15 ^ m0 := by
              rw [hm0_def]
              have ha_le : a ≤ (a+b)*k := by
                have : a ≤ a+b := by omega
                have hk : 1 ≤ k := by omega
                calc
                  a ≤ a+b := this
                  _ ≤ (a+b)*k := by
                    simpa [mul_one] using Nat.mul_le_mul_left (a+b) hk
              have hb_le : b ≤ (a+b)*k := by
                have : b ≤ a+b := by omega
                have hk : 1 ≤ k := by omega
                calc
                  b ≤ a+b := this
                  _ ≤ (a+b)*k := by
                    simpa [mul_one] using Nat.mul_le_mul_left (a+b) hk
              have h3a_dvd : 3 ^ a ∣ 3 ^ ((a+b)*k) := pow_dvd_pow 3 ha_le
              have h5b_dvd : 5 ^ b ∣ 5 ^ ((a+b)*k) := pow_dvd_pow 5 hb_le
              rw [hd_def, show (15 : ℕ) = 3*5 by norm_num, mul_pow]
              apply mul_dvd_mul h3a_dvd h5b_dvd

            have h_dvd_135_sub1 : c ∣ 135 ^ m0 - 1 := by
              rw [hm0_def]

              have h_pow_eq : 135 ^ ((a+b)*k) = (135 ^ k) ^ (a+b) := by
                rw [← pow_mul, mul_comm]
              rw [h_pow_eq]

              have h_sub_one : 135 ^ k - 1 ∣ (135 ^ k) ^ (a+b) - 1 :=
                Nat.sub_one_dvd_pow_sub_one (135 ^ k) (a+b)
              exact (Nat.dvd_trans hc_dvd_135k_sub1 h_sub_one)

            have h_dvd_2025_sub_15 : m ∣ 2025 ^ m0 - 15 ^ m0 := by
              rw [hm_eq]
              have h2025_eq : 2025 ^ m0 - 15 ^ m0 = 15 ^ m0 * (135 ^ m0 - 1) := by
                calc
                  2025 ^ m0 - 15 ^ m0 = ((15 : ℕ) * 135) ^ m0 - 15 ^ m0 := by norm_num
                  _ = (15 ^ m0 * 135 ^ m0) - 15 ^ m0 := by rw [mul_pow]
                  _ = 15 ^ m0 * (135 ^ m0 - 1) := by
                    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              rw [h2025_eq]
              apply mul_dvd_mul h_dvd_15 h_dvd_135_sub1

            have hm0_mem : m0 ∈ S := by
              exact (ih m0 hm0_lt_m) hm0pos

            apply hSdiv m0 hm0_mem m (by omega)
            exact h_dvd_2025_sub_15
      exact hall n hnpos
  · intro h
    trivial