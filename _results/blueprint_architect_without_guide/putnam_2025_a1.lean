import Mathlib
import Architect

open Finset
open Nat
open Set
open scoped BigOperators

section helpers

@[blueprint (statement :=                                                                                                                                      )]
lemma le_of_monotone_succ (f : ℕ → ℕ) (h_nondec : ∀ i, f i ≤ f (i+1)) : ∀ {a b}, a ≤ b → f a ≤ f b := by
  intro a b h
  induction' h with b h ih
  · rfl
  · exact le_trans ih (h_nondec b)

@[blueprint (statement :=                                                                                                            )]
lemma exists_max_of_finite_range (f : ℕ → ℕ) (h_fin : (range f).Finite) : ∃ M ∈ range f, ∀ x ∈ range f, x ≤ M := by
  have h_nonempty : (range f).Nonempty := ⟨f 0, by simp⟩
  let s := h_fin.toFinset
  have h_s_nonempty : s.Nonempty := by
    rcases h_nonempty with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [Set.Finite.mem_toFinset h_fin]
    exact hx
  set M := s.max' h_s_nonempty with hM_def
  have hM_mem_s : M ∈ s := s.max'_mem _
  have hM_max : ∀ x ∈ s, x ≤ M := s.le_max'
  have hM_range : M ∈ range f := (Set.Finite.mem_toFinset h_fin).mp hM_mem_s
  refine ⟨M, hM_range, ?_⟩
  intro x hx
  have hx_mem_s : x ∈ s := (Set.Finite.mem_toFinset h_fin).mpr hx
  exact hM_max x hx_mem_s

@[blueprint (statement :=                                                                                                         )]
lemma exists_eventually_constant (f : ℕ → ℕ) (N0 : ℕ) (h_nondec : ∀ i, f i ≤ f (i+1)) (h_bound : ∀ i, f i ≤ N0) : ∃ R, ∀ r ≥ R, f r = f R := by
  have h_fin : Set.Finite (Set.range f) := by
    have : Set.range f ⊆ Set.Iic N0 := by
      intro x hx; rcases hx with ⟨i, rfl⟩; exact h_bound i
    exact Set.Finite.subset (Set.finite_Iic _) this
  obtain ⟨M, hM_range, hM_max⟩ := exists_max_of_finite_range f h_fin
  rcases hM_range with ⟨R, hR⟩
  have hR_eq : f R = M := hR
  refine ⟨R, λ r hr => ?_⟩
  have h_le : f r ≤ M := hM_max (f r) ⟨r, rfl⟩
  have h_ge : M ≤ f r := by
    have := le_of_monotone_succ f h_nondec hr
    rw [hR_eq] at this
    exact this
  omega

end helpers

@[blueprint (statement :=                                        )]
def g (m n : ℕ → ℕ) (k : ℕ) : ℕ := Nat.gcd (2*m k + 1) (2*n k + 1)

@[blueprint (statement :=                               )]
lemma g_dvd_left (m n : ℕ → ℕ) (k : ℕ) : g m n k ∣ 2*m k + 1 :=
  Nat.gcd_dvd_left _ _

@[blueprint (statement :=                               )]
lemma g_dvd_right (m n : ℕ → ℕ) (k : ℕ) : g m n k ∣ 2*n k + 1 :=
  Nat.gcd_dvd_right _ _

@[blueprint (statement :=                                 )]
lemma not_two_dvd_two_mul_add_one (a : ℕ) : ¬ 2 ∣ 2*a + 1 := by omega

@[blueprint (statement :=                     )]
lemma g_odd (m n : ℕ → ℕ) (k : ℕ) : ¬ 2 ∣ g m n k := by
  intro h
  have h2 : 2 ∣ 2*m k + 1 := Nat.dvd_trans h (g_dvd_left m n k)
  exact not_two_dvd_two_mul_add_one (m k) h2

@[blueprint (statement :=                                          )]
lemma odd_coprime_two_nat {a : ℕ} (ha : ¬ 2 ∣ a) : Nat.Coprime a 2 := by
  apply Nat.coprime_of_dvd
  intro k hkprime hk_a hk_2
  have hk2 : k = 2 := (Nat.prime_dvd_prime_iff_eq hkprime Nat.prime_two).mp hk_2
  subst hk2
  exact ha hk_a

@[blueprint (statement :=                                              )]
lemma odd_mul {a b : ℕ} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) : ¬ 2 ∣ a * b := by
  intro h
  rcases Nat.prime_two.dvd_mul.mp h with (h' | h')
  · exact ha h'
  · exact hb h'

@[blueprint (statement :=                                                                             )]
lemma odd_prod (m n : ℕ → ℕ) (k : ℕ) (r : ℕ) : ¬ 2 ∣ (∏ i ∈ range r, g m n (k + i)) := by
  induction' r with r ih
  · simp
  · rw [Finset.prod_range_succ]
    apply odd_mul ih (g_odd m n (k + r))

@[blueprint (statement :=                                                                                             )]
lemma cross_mul_eq (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (h_recurrence : ∀ k, (m (k+1) : ℚ) / (n (k+1) : ℚ) = (2*(m k : ℚ)+1)/(2*(n k : ℚ)+1)) (k : ℕ) :
    m (k+1) * (2*n k + 1) = n (k+1) * (2*m k + 1) := by
  have hpos_nk1 : (0 : ℚ) < n (k+1) := by exact_mod_cast hn (k+1)
  have hpos_nk : (0 : ℚ) < n k := by exact_mod_cast hn k
  have hpos_denom1 : (0 : ℚ) < 2*(n k : ℚ)+1 := by
    nlinarith [hpos_nk]
  have h_eq : (m (k+1) : ℚ) * (2*(n k : ℚ)+1) = (n (k+1) : ℚ) * (2*(m k : ℚ)+1) := by
    have htemp := h_recurrence k
    field_simp [hpos_nk1.ne.symm, hpos_denom1.ne.symm] at htemp
    exact htemp
  have h_eq_nat : ((m (k+1) * (2*n k + 1) : ℕ) : ℚ) = ((n (k+1) * (2*m k + 1) : ℕ) : ℚ) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_two] using h_eq
  exact_mod_cast h_eq_nat

@[blueprint
  (statement :=                                                          )
  (proof :=                                                                                                                                                                          )]
lemma eq_gcd_mul (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (h_coprime : ∀ k, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k, (m (k+1) : ℚ) / (n (k+1) : ℚ) = (2*(m k : ℚ)+1)/(2*(n k : ℚ)+1)) (k : ℕ) :
    g m n k * m (k+1) = 2*m k + 1 ∧ g m n k * n (k+1) = 2*n k + 1 := by
  set A := 2*m k + 1 with hA
  set B := 2*n k + 1 with hB
  set u := m (k+1) with hu
  set v := n (k+1) with hv
  have hu_pos : 0 < u := hm (k+1)
  have hv_pos : 0 < v := hn (k+1)
  have h_cop : Nat.Coprime u v := h_coprime (k+1) (Nat.succ_pos k)
  have h_eq : u * B = v * A := by
    simpa [hu, hv, hA, hB] using cross_mul_eq m n hm hn h_recurrence k
  have h_exists : ∃ d, A = u * d ∧ B = v * d := by
    have hu_dvd : u ∣ A := by
      have h_dvd : u ∣ A * v := by
        rw [mul_comm A v]
        rw [← h_eq]
        exact ⟨B, rfl⟩
      exact h_cop.dvd_of_dvd_mul_right h_dvd
    have hv_dvd : v ∣ B := by
      have h_dvd : v ∣ u * B := by
        rw [h_eq]
        exact ⟨A, rfl⟩
      have h_dvd' : v ∣ B * u := by
        simpa [mul_comm] using h_dvd
      exact h_cop.symm.dvd_of_dvd_mul_right h_dvd'
    rcases hu_dvd with ⟨d, hd⟩
    have hdB : B = v * d := by
      have h_eq2 : u * B = u * (v * d) := by
        calc
          u * B = v * A := h_eq
          _ = v * (u * d) := by rw [hd]
          _ = (v * u) * d := by rw [mul_assoc]
          _ = (u * v) * d := by rw [mul_comm v u]
          _ = u * (v * d) := by rw [mul_assoc]
      exact Nat.mul_left_cancel hu_pos h_eq2
    exact ⟨d, hd, hdB⟩
  rcases h_exists with ⟨d, hdA, hdB⟩
  have h_gcd_eq_d : g m n k = d := by
    dsimp [g]
    rw [← hA, ← hB, hdA, hdB]
    rw [Nat.gcd_mul_right u d v]
    rw [h_cop.gcd_eq_one, one_mul]
  constructor
  · calc
      g m n k * u = d * u := by rw [h_gcd_eq_d]
      _ = u * d := mul_comm d u
      _ = A := hdA.symm
  · calc
      g m n k * v = d * v := by rw [h_gcd_eq_d]
      _ = v * d := mul_comm d v
      _ = B := hdB.symm

@[blueprint (statement :=                                                              )]
lemma diff_recurrence (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (h_coprime : ∀ k, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k, (m (k+1) : ℚ) / (n (k+1) : ℚ) = (2*(m k : ℚ)+1)/(2*(n k : ℚ)+1)) (k : ℕ) :
    (g m n k : ℤ) * ((m (k+1) : ℤ) - (n (k+1) : ℤ)) = 2 * ((m k : ℤ) - (n k : ℤ)) := by
  have h_eq := eq_gcd_mul m n hm hn h_coprime h_recurrence k
  rcases h_eq with ⟨h_eq1, h_eq2⟩
  have h_eq1' : (g m n k : ℤ) * (m (k+1) : ℤ) = (2 : ℤ) * (m k : ℤ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] using congrArg (fun x : ℕ => (x : ℤ)) h_eq1
  have h_eq2' : (g m n k : ℤ) * (n (k+1) : ℤ) = (2 : ℤ) * (n k : ℤ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] using congrArg (fun x : ℕ => (x : ℤ)) h_eq2
  calc
    (g m n k : ℤ) * ((m (k+1) : ℤ) - (n (k+1) : ℤ)) = ((g m n k : ℤ) * (m (k+1) : ℤ)) - ((g m n k : ℤ) * (n (k+1) : ℤ)) := by ring
    _ = ((2 : ℤ) * (m k : ℤ) + 1) - ((2 : ℤ) * (n k : ℤ) + 1) := by rw [h_eq1', h_eq2']
    _ = (2 : ℤ) * ((m k : ℤ) - (n k : ℤ)) := by ring

@[blueprint (statement :=                                                                      )]
lemma odd_dvd_of_dvd_mul_two_int {a : ℕ} (ha : ¬ 2 ∣ a) {x : ℤ} (hdiv : (a : ℤ) ∣ 2 * x) : (a : ℤ) ∣ x := by
  have hcop : Nat.Coprime a 2 := odd_coprime_two_nat ha
  have hcop' : IsCoprime (a : ℤ) (2 : ℤ) := hcop.isCoprime
  exact hcop'.dvd_of_dvd_mul_left hdiv

@[blueprint (statement :=                                                  )]
lemma g_dvd_diff (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (h_coprime : ∀ k, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k, (m (k+1) : ℚ) / (n (k+1) : ℚ) = (2*(m k : ℚ)+1)/(2*(n k : ℚ)+1)) (k : ℕ) :
    (g m n k : ℤ) ∣ (m k : ℤ) - (n k : ℤ) := by
  have h_left : (g m n k : ℤ) ∣ (2*m k + 1 : ℤ) := by exact_mod_cast g_dvd_left m n k
  have h_right : (g m n k : ℤ) ∣ (2*n k + 1 : ℤ) := by exact_mod_cast g_dvd_right m n k
  have h_diff : (g m n k : ℤ) ∣ (2*m k + 1 : ℤ) - (2*n k + 1 : ℤ) := dvd_sub h_left h_right
  have h_eq : (2*m k + 1 : ℤ) - (2*n k + 1 : ℤ) = 2 * ((m k : ℤ) - (n k : ℤ)) := by ring
  rw [h_eq] at h_diff
  exact odd_dvd_of_dvd_mul_two_int (g_odd m n k) h_diff

@[blueprint (statement :=                                                                                                 )]
lemma prod_mul_D (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (h_coprime : ∀ k, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k, (m (k+1) : ℚ) / (n (k+1) : ℚ) = (2*(m k : ℚ)+1)/(2*(n k : ℚ)+1)) (k : ℕ) (r : ℕ) :
    (∏ i ∈ range r, (g m n (k + i) : ℤ)) * ((m (k + r) : ℤ) - (n (k + r) : ℤ)) = (2^r : ℤ) * ((m k : ℤ) - (n k : ℤ)) := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      rw [Finset.prod_range_succ]
      have h_add : k + (r+1) = (k+r)+1 := by omega
      rw [h_add]
      have h_rec := diff_recurrence m n hm hn h_coprime h_recurrence (k+r)
      rw [mul_assoc]
      rw [h_rec]
      rw [← mul_assoc, mul_comm (∏ i ∈ range r, (g m n (k + i) : ℤ)) (2 : ℤ), mul_assoc]
      rw [ih]
      rw [pow_succ]
      ring

@[blueprint
  (statement :=                                                                                       )
  (proof :=                                                                                                                                     )]
lemma prod_g_dvd_D (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (h_coprime : ∀ k, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k, (m (k+1) : ℚ) / (n (k+1) : ℚ) = (2*(m k : ℚ)+1)/(2*(n k : ℚ)+1)) (k : ℕ) (r : ℕ) :
    (∏ i ∈ range r, (g m n (k + i) : ℤ)) ∣ (m k : ℤ) - (n k : ℤ) := by
  set P := ∏ i ∈ range r, (g m n (k + i) : ℤ) with hP
  set Dk := (m k : ℤ) - (n k : ℤ) with hDk
  set Dkr := (m (k + r) : ℤ) - (n (k + r) : ℤ) with hDkr
  have hprod := prod_mul_D m n hm hn h_coprime h_recurrence k r
  have hdiv : P ∣ (2^r : ℤ) * Dk := by
    rw [← hprod]
    exact ⟨Dkr, by ring⟩
  have h_odd_nat : ¬ 2 ∣ (∏ i ∈ range r, g m n (k + i)) := odd_prod m n k r
  have h_coprime_nat_two : Nat.Coprime (∏ i ∈ range r, g m n (k + i)) 2 :=
    odd_coprime_two_nat h_odd_nat
  have h_coprime_nat_pow : Nat.Coprime (∏ i ∈ range r, g m n (k + i)) (2 ^ r) :=
    h_coprime_nat_two.pow_right r
  have h_coprime_int : IsCoprime (P : ℤ) ((2 : ℤ) ^ r) := by
    have h_cast := h_coprime_nat_pow.cast (R := ℤ)
    simpa [Nat.cast_prod, Nat.cast_pow, P] using h_cast
  exact h_coprime_int.dvd_of_dvd_mul_left hdiv

@[blueprint (statement :=                          )]
lemma g_pos (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k) (k : ℕ) : 0 < g m n k := by
  unfold g
  apply Nat.gcd_pos_of_pos_left
  omega

@[blueprint (statement :=                                                        )]
lemma g_prod_pos (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k) (r : ℕ) : 0 < (∏ i ∈ range r, g m n i) := by
  apply Finset.prod_pos
  intro i hi
  exact g_pos m n hm hn i

@[blueprint (statement :=                      )]
lemma natAbs_pos (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k) (h_distinct : m 0 ≠ n 0) :
    0 < Int.natAbs ((m 0 : ℤ) - (n 0 : ℤ)) := by
  apply Int.natAbs_pos.mpr
  intro hzero
  have : (m 0 : ℤ) = (n 0 : ℤ) := sub_eq_zero.mp hzero
  have : m 0 = n 0 := by exact_mod_cast this
  exact h_distinct this

@[blueprint (statement :=                                              )]
lemma prod_le_natAbs (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (h_coprime : ∀ k, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k, (m (k+1) : ℚ) / (n (k+1) : ℚ) = (2*(m k : ℚ)+1)/(2*(n k : ℚ)+1))
    (h_distinct : m 0 ≠ n 0) (r : ℕ) : (∏ i ∈ range r, g m n i) ≤ Int.natAbs ((m 0 : ℤ) - (n 0 : ℤ)) := by
  have hprod_pos : 0 < (∏ i ∈ range r, g m n i) := g_prod_pos m n hm hn r
  have hnatabs_pos : 0 < Int.natAbs ((m 0 : ℤ) - (n 0 : ℤ)) := natAbs_pos m n hm hn h_distinct
  have hdivℤ : (∏ i ∈ range r, (g m n i : ℤ)) ∣ (m 0 : ℤ) - (n 0 : ℤ) := by
    have h := prod_g_dvd_D m n hm hn h_coprime h_recurrence 0 r
    simpa [zero_add] using h
  have hdivℕ : (∏ i ∈ range r, g m n i) ∣ Int.natAbs ((m 0 : ℤ) - (n 0 : ℤ)) := by
    have h := (Int.natAbs_dvd_natAbs.2 hdivℤ)
    rw [← Nat.cast_prod, Int.natAbs_natCast] at h
    exact h
  exact Nat.le_of_dvd hnatabs_pos hdivℕ

@[blueprint (statement :=                                                               )]
lemma prod_nondec (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k) (r : ℕ) :
    (∏ i ∈ range r, g m n i) ≤ (∏ i ∈ range (r+1), g m n i) := by
  rw [Finset.prod_range_succ]
  have h : 1 ≤ g m n r := by
    have hp := g_pos m n hm hn r
    omega
  have h' : (∏ i ∈ range r, g m n i) * 1 ≤ (∏ i ∈ range r, g m n i) * g m n r :=
    Nat.mul_le_mul_left _ h
  simpa [mul_comm] using h'

@[blueprint
  (statement :=                                                                                                                                                                                                                                                                                                                                    )
  (proof :=

                                                                                                                                                                                                                                                                                                                                                                                                                               )]
theorem putnam_2025_a1
  (m n : ℕ → ℕ)
  (hm : ∀ k : ℕ, 0 < m k)
  (hn : ∀ k : ℕ, 0 < n k)
  (h_distinct : m 0 ≠ n 0)
  (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
  (h_recurrence : ∀ k : ℕ,
    (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
  {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite := by
  have hg_pos : ∀ k, 0 < g m n k := g_pos m n hm hn
  have hg_odd : ∀ k, ¬ 2 ∣ g m n k := g_odd m n
  have hg_ge_two_of_ne_one : ∀ k, g m n k ≠ 1 → 2 ≤ g m n k := by
    intro k h
    have hp := hg_pos k
    omega
  have h_prod_nondec : ∀ r, (∏ i ∈ range r, g m n i) ≤ (∏ i ∈ range (r+1), g m n i) :=
    prod_nondec m n hm hn
  have h_prod_le_natAbs : ∀ r, (∏ i ∈ range r, g m n i) ≤ Int.natAbs ((m 0 : ℤ) - (n 0 : ℤ)) :=
    prod_le_natAbs m n hm hn h_coprime h_recurrence h_distinct
  have h_exists_constant : ∃ R, ∀ r ≥ R, (∏ i ∈ range r, g m n i) = (∏ i ∈ range R, g m n i) := by
    apply exists_eventually_constant (λ r => ∏ i ∈ range r, g m n i) (Int.natAbs ((m 0 : ℤ) - (n 0 : ℤ))) h_prod_nondec h_prod_le_natAbs
  rcases h_exists_constant with ⟨R, hR⟩
  have h_g_after : ∀ k, R ≤ k → g m n k = 1 := by
    intro k hk
    have hPk := hR k hk
    have hPk_succ := hR (k+1) (by omega)
    have hprod_succ : (∏ i ∈ range (k+1), g m n i) = (∏ i ∈ range k, g m n i) * g m n k := by
      simp [Finset.prod_range_succ]
    rw [hprod_succ] at hPk_succ
    rw [← hPk] at hPk_succ
    have hpos : 0 < (∏ i ∈ range k, g m n i) := g_prod_pos m n hm hn k
    have h_eq : (∏ i ∈ range k, g m n i) * g m n k = (∏ i ∈ range k, g m n i) * 1 := by
      rw [mul_one]; exact hPk_succ
    exact Nat.eq_of_mul_eq_mul_left hpos h_eq
  have h_set : {k | g m n k ≠ 1} ⊆ {k | k < R} := by
    intro k hk
    by_contra! H
    have hkR : R ≤ k := Nat.le_of_not_lt H
    have hg_eq1 := h_g_after k hkR
    exact hk hg_eq1
  have h_equiv : {k | ¬ Nat.Coprime (2 * m k + 1) (2 * n k + 1)} = {k | g m n k ≠ 1} := by
    ext k; simp [g, Nat.coprime_iff_gcd_eq_one]
  rw [h_equiv]
  exact Set.Finite.subset (Set.finite_Iio R) h_set
