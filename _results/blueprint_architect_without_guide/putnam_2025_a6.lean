import Mathlib
import Architect

set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option pp.fullNames true
set_option pp.structureInstances true

set_option relaxedAutoImplicit false
set_option autoImplicit false

set_option pp.coercions.types true
set_option pp.funBinderTypes true
set_option pp.letVarTypes true
set_option pp.piBinderTypes true

set_option maxHeartbeats 400000

open Finset

@[blueprint (statement :=                                                                                         )]
def b : ℕ → ℤ
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

@[blueprint (statement :=                                            )]
def d (n : ℕ) : ℤ := 4*b n + 1

@[blueprint (statement :=                                                              )]
lemma d_recurrence (n : ℕ) : 2 * d (n+1) = d n ^ 2 + 9 := by
  unfold d
  simp [b]
  ring

@[blueprint (statement :=                                             )]
def a (n : ℕ) : ℤ := ∏ i ∈ range n, d i

@[blueprint (statement :=                                                       )]
lemma a_succ (n : ℕ) : a (n+1) = a n * d n := by
  unfold a
  rw [Finset.prod_range_succ]

@[blueprint
  (statement :=
                                                                                                     )]
lemma b_2n_congruence (n : ℕ) : ∃ C : ℤ, b (2*n) = a n * b n + b n + C * (b n)^2 := by
  let f : ℤ → ℤ := λ x => 2*x^2 + x + 1
  have hb_iter : ∀ n : ℕ, b n = (f^[ n]) 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [b, Function.iterate_succ', Function.comp_apply, ih]
  have h_iter_cong : ∀ (m : ℕ) (x : ℤ), ∃ C : ℤ, (f^[ m]) x = a m * x + b m + C * x^2 := by
    intro m x
    induction m with
    | zero =>
        refine ⟨0, ?_⟩
        simp [a, b, Function.iterate_zero]
    | succ m ih =>
        rcases ih with ⟨C, h⟩
        rw [Function.iterate_succ', Function.comp_apply, h]
        set A := a m with hA
        set B := b m with hB
        have hcalc : f (A*x + B + C*x^2) = (A*(4*B+1))*x + (2*B^2 + B + 1) + x^2*(2*A^2 + 4*B*C + C + 4*A*C*x + 2*C^2*x^2) := by
          unfold f
          ring
        have ha_succ : a (m+1) = A*(4*B+1) := by
          calc
            a (m+1) = (∏ i ∈ range (m+1), d i) := rfl
            _ = (∏ i ∈ range m, d i) * d m := by rw [prod_range_succ]
            _ = a m * d m := rfl
            _ = A * (4*B+1) := by rw [hA, hB, d]
        have hb_succ : b (m+1) = 2*B^2 + B + 1 := by
          rw [hB, b]
        rw [ha_succ, hb_succ]
        refine ⟨2*A^2 + 4*B*C + C + 4*A*C*x + 2*C^2*x^2, ?_⟩
        rw [hcalc]
        ring
  have hiter : b (2*n) = (f^[ n]) (b n) := by
    calc
      b (2*n) = (f^[ 2*n]) 0 := hb_iter _
      _ = (f^[ n + n]) 0 := by rw [Nat.two_mul]
      _ = (f^[ n]) ((f^[ n]) 0) := by rw [Function.iterate_add, Function.comp_apply]
      _ = (f^[ n]) (b n) := by rw [hb_iter]
  rw [hiter]
  exact h_iter_cong n (b n)

@[blueprint
  (statement :=                                                                                                             )]
def S : ℕ → ℤ → ℤ
  | 0 => λ _ => 0
  | n+1 => λ x => a n ^ 2 + S n x + 4 * (b n + a n * x) * S n x + 4 * x ^ 2 * (S n x) ^ 2

@[blueprint
  (statement :=                                                                                                                                              )]
lemma f_iter_rep (n : ℕ) (x : ℤ) : (Nat.iterate (λ y : ℤ => 2*y^2 + y + 1) n) x = b n + a n * x + 2 * x^2 * S n x := by
  induction n with
  | zero =>
      simp [b, a, S, Function.iterate_zero]
  | succ k IH =>
      rw [Function.iterate_succ_apply', IH]
      rw [b, a_succ, S, d]
      ring

@[blueprint
  (statement :=                                                                             )]
lemma C_even (n : ℕ) : ∃ C' : ℤ, b (2*n) = a n * b n + b n + 2 * C' * (b n)^2 := by
  rcases b_2n_congruence n with ⟨C, h⟩
  have hrep := f_iter_rep n (b n)
  set f := λ y : ℤ => 2*y^2 + y + 1 with hf
  have hb_iter : ∀ n : ℕ, b n = (Nat.iterate f n) 0 := by
    intro n
    induction' n with k ih
    · rfl
    · rw [Function.iterate_succ' f k, Function.comp_apply, ← ih]
      rfl
  have h_double : b (2*n) = (Nat.iterate f n) (b n) := by
    calc
      b (2*n) = (Nat.iterate f (2*n)) 0 := by rw [hb_iter (2*n)]
      _ = (Nat.iterate f (n + n)) 0 := by rw [two_mul]
      _ = ((Nat.iterate f n) ∘ (Nat.iterate f n)) 0 := by rw [Function.iterate_add]
      _ = (Nat.iterate f n) ((Nat.iterate f n) 0) := rfl
      _ = (Nat.iterate f n) (b n) := by rw [hb_iter n]
  have h_iter_eq : (Nat.iterate f n) (b n) = a n * b n + b n + C * (b n)^2 := by
    rw [← h_double, h]
  have h_eq_rhs : a n * b n + b n + C * (b n)^2 = a n * b n + b n + 2 * (b n)^2 * S n (b n) := by
    calc
      a n * b n + b n + C * (b n)^2 = (Nat.iterate f n) (b n) := by rw [← h_iter_eq]
      _ = b n + a n * b n + 2 * (b n)^2 * S n (b n) := by rw [hrep]
      _ = a n * b n + b n + 2 * (b n)^2 * S n (b n) := by ring
  have h_mul_eq : C * (b n)^2 = 2 * (b n)^2 * S n (b n) := by
    apply add_left_cancel (a := a n * b n + b n) ?_
    calc
      (a n * b n + b n) + C * (b n)^2 = a n * b n + b n + C * (b n)^2 := by ring
      _ = a n * b n + b n + 2 * (b n)^2 * S n (b n) := h_eq_rhs
      _ = (a n * b n + b n) + 2 * (b n)^2 * S n (b n) := by ring
  by_cases hzero : b n = 0
  · use 0
    simpa [hzero] using h
  · have hsq_ne_zero : (b n)^2 ≠ 0 := pow_ne_zero 2 hzero
    have h_sub_zero : C - 2 * S n (b n) = 0 := by
      have hprod : (C - 2 * S n (b n)) * (b n)^2 = 0 := by
        calc
          (C - 2 * S n (b n)) * (b n)^2 = C*(b n)^2 - 2*(b n)^2 * S n (b n) := by ring
          _ = (C*(b n)^2) - (C*(b n)^2) := by rw [h_mul_eq]
          _ = 0 := by ring
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod with hsub | hsq
      · exact hsub
      · exfalso; exact hsq_ne_zero hsq
    have hC : C = 2 * S n (b n) := by
      linarith
    use S n (b n)
    rw [hC] at h
    simpa using h

@[blueprint
  (statement :=                                                   )]
lemma b_add_two_mod_four (n : ℕ) : b (n+2) ≡ b n [ZMOD (4 : ℤ)] := by
  induction n with
  | zero =>
      decide
  | succ n ih =>
      have hsq : (b (n+2)) ^ 2 ≡ (b n) ^ 2 [ZMOD (4 : ℤ)] := by
        simpa [pow_two] using ih.mul ih
      have h2 : (2 : ℤ) * (b (n+2)) ^ 2 ≡ (2 : ℤ) * (b n) ^ 2 [ZMOD (4 : ℤ)] := by
        exact (Int.ModEq.refl (2 : ℤ)).mul hsq
      have hsum : (2 : ℤ) * (b (n+2)) ^ 2 + b (n+2) ≡ (2 : ℤ) * (b n) ^ 2 + b n [ZMOD (4 : ℤ)] :=
        h2.add ih
      have hgoal : (2 : ℤ) * (b (n+2)) ^ 2 + b (n+2) + 1 ≡ (2 : ℤ) * (b n) ^ 2 + b n + 1 [ZMOD (4 : ℤ)] :=
        hsum.add (Int.ModEq.refl 1)
      have hb3 : b (n+3) = (2 : ℤ) * (b (n+2)) ^ 2 + b (n+2) + 1 := by
        simp [b, add_comm, add_left_comm]
      have hb1 : b (n+1) = (2 : ℤ) * (b n) ^ 2 + b n + 1 := by
        simp [b, add_comm, add_left_comm]
      calc
        b (n+3) = (2 : ℤ) * (b (n+2)) ^ 2 + b (n+2) + 1 := hb3
        _ ≡ (2 : ℤ) * (b n) ^ 2 + b n + 1 [ZMOD (4 : ℤ)] := hgoal
        _ = b (n+1) := hb1.symm

@[blueprint
  (statement :=                                                                            )]
lemma b_add_two_pow_mod (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : b (n + 2^k) ≡ b n [ZMOD (2 : ℤ)^(k+1)] := by
  have f_congr {x y M : ℤ} (h : y ≡ x [ZMOD M]) : (2*y^2 + y + 1) ≡ (2*x^2 + x + 1) [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    have hdvd : M ∣ y - x := by
      rw [← dvd_neg, neg_sub]
      rwa [Int.modEq_iff_dvd] at h
    have hfac : (2*x^2 + x +1) - (2*y^2 + y +1) = -((y-x)*(2*(y+x)+1)) := by ring
    rw [hfac]
    apply dvd_neg.mpr
    apply hdvd.mul_right
  have ha_mod_two (n : ℕ) : a n ≡ 1 [ZMOD (2 : ℤ)] := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
        rw [a_succ n]
        have hd : d n ≡ 1 [ZMOD (2 : ℤ)] := by
          dsimp [d]
          have h4 : (4 : ℤ) ≡ 0 [ZMOD (2 : ℤ)] := by native_decide
          have h4b : (4 : ℤ) * b n ≡0 [ZMOD (2 : ℤ)] := by
            simpa [zero_mul] using h4.mul_right (b n)
          calc
            (4 : ℤ) * b n + 1 ≡ 0 + 1 [ZMOD (2 : ℤ)] := Int.ModEq.add h4b (by rfl)
            _ = 1 := by ring
        exact (ih.mul hd).trans (by simp)
  have b_two_pow_dvd (k : ℕ) (hk : 1 ≤ k) : (2 : ℤ)^(k+1) ∣ b (2 ^ k) := by
    refine Nat.le_induction (by native_decide) (λ m hm h_ih => ?_) k hk
    rcases h_ih with ⟨t, ht⟩
    have hcong := b_2n_congruence (2^m)
    rcases hcong with ⟨C, hc⟩
    have h2 : 2 * (2^m : ℕ) = (2^(m+1) : ℕ) := by ring
    rw [h2] at hc
    rw [ht] at hc
    have hfactor : a (2^m) * (2^(m+1)*t) + (2^(m+1)*t) + C * ((2^(m+1)*t))^2 =
        (2 : ℤ)^(m+1) * (t*(a (2^m) +1) + C * (2 : ℤ)^( m+1)*t^2) := by ring
    rw [hfactor] at hc
    rw [hc]
    have hpow : (2 : ℤ)^(m+2) = (2 : ℤ)^(m+1) * 2 := by ring
    rw [hpow]
    apply mul_dvd_mul_left
    have h2_dvd_second : (2 : ℤ) ∣ C * (2 : ℤ)^( m+1)*t^2 := by
      have hq : (2 : ℤ)^(m+1) = 2 * (2 : ℤ)^m := by ring
      rw [hq]
      use C * (2 : ℤ)^m * t^2
      ring
    have h2_dvd_first : (2 : ℤ) ∣ t*(a (2^m) +1) := by
      have ha_even : (2 : ℤ) ∣ a (2^m) +1 := by
        have ha_minus_one : (2 : ℤ) ∣ a (2^m) - 1 := by
          have h := (Int.modEq_iff_dvd.mp (ha_mod_two (2^m)))
          rwa [← dvd_neg, neg_sub] at h
        have : a (2^m) + 1 = (a (2^m) - 1) + 2 := by ring
        rw [this]
        exact dvd_add ha_minus_one (by norm_num)
      exact dvd_mul_of_dvd_right ha_even t
    apply dvd_add h2_dvd_first h2_dvd_second
  have hbase : b (0 + 2^k) ≡ b 0 [ZMOD (2 : ℤ)^(k+1)] := by
    simp [b]
    apply (Int.modEq_zero_iff_dvd.mpr (b_two_pow_dvd k hk))
  induction n with
  | zero => exact hbase
  | succ n ih =>
      have h_eq1 : b ((n+1) + 2^k) = (2 : ℤ) * (b (n + 2^k))^2 + b (n + 2^k) + 1 := by
        rw [show (n+1) + 2^k = (n + 2^k) + 1 by ring, b]
      have h_eq2 : b (n+1) = (2 : ℤ) * (b n)^2 + b n + 1 := by rw [b]
      rw [h_eq1, h_eq2]
      apply f_congr
      exact ih

@[blueprint
  (statement :=                                                                            )]
lemma d_congr (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : d (n + 2^k) ≡ d n [ZMOD (2 : ℤ)^(k+3)] := by
  rw [Int.modEq_iff_dvd]
  have hmod : (2 : ℤ)^(k+1) ∣ b (n + 2^k) - b n := by
    have h := b_add_two_pow_mod k hk n
    rw [Int.modEq_iff_dvd] at h
    have : b (n + 2^k) - b n = -(b n - b (n + 2^k)) := by ring
    rw [this]
    exact dvd_neg.mpr h
  have hdiv' : (4 : ℤ) * ((2 : ℤ)^(k+1)) ∣ (4 : ℤ) * (b (n + 2^k) - b n) :=
    mul_dvd_mul_left (4 : ℤ) hmod
  have hpow_eq : (4 : ℤ) * ((2 : ℤ)^(k+1)) = ((2 : ℤ)^(k+3)) := by ring
  rw [hpow_eq] at hdiv'
  have hd_eq_diff : d (n + 2^k) - d n = 4 * (b (n + 2^k) - b n) := by
    simp [d]; ring
  have hd_eq_goal : d n - d (n + 2^k) = -(4 * (b (n + 2^k) - b n)) := by
    calc
      d n - d (n + 2^k) = -(d (n + 2^k) - d n) := by ring
      _ = -(4 * (b (n + 2^k) - b n)) := by rw [hd_eq_diff]
  rw [hd_eq_goal]
  exact dvd_neg.mpr hdiv'

@[blueprint
  (statement :=                                                                                           )]
lemma a_sq_mod (k : ℕ) (hk : 1 ≤ k) : a (2^(k+1)) ≡ (a (2^k))^2 [ZMOD (2 : ℤ)^(k+3)] := by
  set n := (2 : ℕ)^k with hn
  have h2pow : (2 : ℕ)^(k+1) = n + n := by
    calc
      (2 : ℕ)^(k+1) = (2 : ℕ)^k * 2 := by
        simpa using Nat.pow_succ (2 : ℕ) k
      _ = n * 2 := rfl
      _ = n + n := by ring
  have ha_split : a (2^(k+1)) = a n * (∏ i ∈ range n, d (n + i)) := by
    calc
      a (2^(k+1)) = ∏ i ∈ range (2^(k+1)), d i := rfl
      _ = ∏ i ∈ range (n + n), d i := by rw [h2pow]
      _ = (∏ i ∈ range n, d i) * (∏ i ∈ range n, d (n + i)) := by rw [Finset.prod_range_add d n n]
      _ = a n * (∏ i ∈ range n, d (n + i)) := rfl
  have hprod_eq : (∏ i ∈ range n, d (n + i)) ≡ a n [ZMOD (2 : ℤ)^(k+3)] := by
    calc
      (∏ i ∈ range n, d (n + i)) ≡ (∏ i ∈ range n, d i) [ZMOD (2 : ℤ)^(k+3)] := by
        refine Int.ModEq.prod ?_
        intro i hi
        have h := d_congr k hk i
        simpa [add_comm, hn] using h
      _ = a n := rfl
  have h_mul : a n * (∏ i ∈ range n, d (n + i)) ≡ a n * a n [ZMOD (2 : ℤ)^(k+3)] :=
    Int.ModEq.mul (Int.ModEq.refl (a n)) hprod_eq
  calc
    a (2^(k+1)) = a n * (∏ i ∈ range n, d (n + i)) := ha_split
    _ ≡ a n * a n [ZMOD (2 : ℤ)^(k+3)] := h_mul
    _ = (a n)^2 := by ring
    _ = (a (2^k))^2 := rfl

@[blueprint
  (statement :=                                                                            )]
lemma a_val (k : ℕ) (hk : 1 ≤ k) : padicValInt 2 (a (2 ^ k) - 1) = k +1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

  have hlemma_val_one : ∀ n : ℕ, padicValInt 2 (a n + 1) = 1 := by
    have hmod2_and_4 : ∀ n : ℕ, (a n ≡ 1 [ZMOD (2 : ℤ)]) ∧ (a n ≡ 1 [ZMOD (4 : ℤ)]) := by
      intro n
      induction' n with n ih
      · exact ⟨by simp [a], by simp [a]⟩
      · rcases ih with ⟨ih2, ih4⟩
        have hd2 : d n ≡ 1 [ZMOD (2 : ℤ)] := by
          unfold d
          rw [Int.modEq_iff_dvd]
          have h : (2 : ℤ) ∣ 4*b n := by
            use 2*b n
            ring
          simp [h]
        have hd4 : d n ≡ 1 [ZMOD (4 : ℤ)] := by
          unfold d
          rw [Int.modEq_iff_dvd]
          simp
        have h2 : a (n+1) ≡ 1 [ZMOD (2 : ℤ)] := by
          rw [a, Finset.prod_range_succ]
          exact Int.ModEq.mul ih2 hd2
        have h4 : a (n+1) ≡ 1 [ZMOD (4 : ℤ)] := by
          rw [a, Finset.prod_range_succ]
          exact Int.ModEq.mul ih4 hd4
        exact ⟨h2, h4⟩
    intro n
    rcases hmod2_and_4 n with ⟨hmod2, hmod4⟩
    have hpos : a n + 1 ≠ 0 := by
      intro hzero
      have : a n = -1 := by linarith
      rw [this] at hmod4
      have : ¬ ((-1 : ℤ) ≡ 1 [ZMOD (4 : ℤ)]) := by decide
      exact this hmod4
    have h2 : (2 : ℤ)^1 ∣ a n + 1 := by
      rcases (Int.modEq_iff_dvd.mp hmod2) with hdiv

      have hdiv' : (2 : ℤ) ∣ a n - 1 := by
        simpa [sub_eq_add_neg] using dvd_neg.mpr hdiv
      have hsum : (2 : ℤ) ∣ a n + 1 := by
        have : a n + 1 = (a n - 1) + 2 := by ring
        rw [this]
        exact hdiv'.add (dvd_refl (2 : ℤ))
      exact hsum
    have h4 : ¬ (2 : ℤ)^2 ∣ a n + 1 := by
      rcases (Int.modEq_iff_dvd.mp hmod4) with hdiv4

      have hdiv4' : (4 : ℤ) ∣ a n - 1 := by
        simpa [sub_eq_add_neg] using dvd_neg.mpr hdiv4
      intro h4div

      have hdiff : (4 : ℤ) ∣ (a n + 1) - (a n - 1) := dvd_sub h4div hdiv4'
      have : (a n + 1) - (a n - 1) = 2 := by ring
      rw [this] at hdiff
      have : ¬ (4 : ℤ) ∣ 2 := by norm_num
      exact this hdiff
    rcases (padicValInt_dvd_iff (n := 1) (a := a n + 1)).mp h2 with (hzero | hle1)
    · exact absurd hzero hpos
    · have hnotle2 : ¬ 2 ≤ padicValInt 2 (a n + 1) := by
        intro hle2
        have h4' : (2 : ℤ)^2 ∣ a n + 1 :=
          (padicValInt_dvd_iff (n := 2) (a := a n + 1)).mpr (Or.inr hle2)
        exact h4 h4'
      have h_lt : padicValInt 2 (a n + 1) < 2 := Nat.lt_of_not_ge hnotle2
      have h_eq : padicValInt 2 (a n + 1) = 1 := by
        apply Nat.eq_of_le_of_lt_succ hle1
        simpa [add_comm] using h_lt
      exact h_eq

  refine Nat.le_induction ?_ (fun m hm ih => ?_) k hk
  ·
    have ha2 : a 2 = 5 := by
      unfold a
      simp [Finset.prod_range_succ, d, b]
    have h2pow : (2 : ℕ)^1 = 2 := by norm_num
    rw [h2pow]
    rw [ha2]
    norm_num

    have h2div : (2 : ℤ)^2 ∣ (4 : ℤ) := by norm_num
    have h3not : ¬ (2 : ℤ)^3 ∣ (4 : ℤ) := by norm_num
    have hne : (4 : ℤ) ≠ 0 := by norm_num
    rcases (padicValInt_dvd_iff (n := 2) (a := (4 : ℤ))).mp h2div with (hzero | hle)
    · exact absurd hzero hne
    · have hnotle3 : ¬ 3 ≤ padicValInt 2 (4 : ℤ) := by
        intro hle3
        have : (2 : ℤ)^3 ∣ (4 : ℤ) := (padicValInt_dvd_iff (n := 3) (a := (4 : ℤ))).mpr (Or.inr hle3)
        exact h3not this
      have hlt : padicValInt 2 (4 : ℤ) < 3 := Nat.lt_of_not_ge hnotle3
      exact Nat.eq_of_le_of_lt_succ hle hlt
  ·
    set x := a (2^m) with hx_def
    have hpad_x1 : padicValInt 2 (x - 1) = m+1 := ih
    have hx1_ne : x - 1 ≠ 0 := by
      intro hzero
      have : padicValInt 2 (x - 1) = 0 := by simpa [hzero] using padicValInt.zero 2
      rw [hpad_x1] at this
      omega
    have hdiv_x1 : (2 : ℤ)^(m+1) ∣ x - 1 := by
      have := padicValInt_dvd (p := 2) (a := x -1)
      rw [hpad_x1] at this
      exact this
    have hpad_xp1 : padicValInt 2 (x + 1) = 1 := hlemma_val_one (2^ m)
    have hxp1_ne : x + 1 ≠ 0 := by
      intro hzero
      have : padicValInt 2 (x + 1) = 0 := by simpa [hzero] using padicValInt.zero 2
      rw [hpad_xp1] at this
      omega
    have hdiv_xp1 : (2 : ℤ) ∣ x + 1 := by
      have := padicValInt_dvd (p := 2) (a := x + 1)
      rw [hpad_xp1] at this
      simpa using this
    have hpad_xsq : padicValInt 2 (x^2 - 1) = m+2 := by
      rw [show x^2 - 1 = (x-1)*(x+1) by ring]
      rw [padicValInt.mul hx1_ne hxp1_ne, hpad_x1, hpad_xp1]
    have hdiv_xsq : (2 : ℤ)^( m+2) ∣ x^2 - 1 := by
      rw [show x^2 - 1 = (x-1)*(x+1) by ring]
      rw [pow_succ]
      exact mul_dvd_mul hdiv_x1 hdiv_xp1
    have hmod_div : (2 : ℤ)^( m+3) ∣ x^2 - a (2^(m+1)) := Int.modEq_iff_dvd.mp (a_sq_mod m hm)
    have hdiv_copy : (2 : ℤ)^(m+3) ∣ x^2 - a (2^(m+1)) := hmod_div
    rcases hmod_div with ⟨t, ht⟩

    have ha_eq : a (2^(m+1)) = x^2 - t * (2 : ℤ)^(m+3) := by linarith
    have h2 : (2 : ℤ)^(m+2) ∣ a (2^(m+1)) -1 := by
      rw [ha_eq]
      have : (x^2 - t*(2 : ℤ)^( m+3)) - 1 = (x^2 -1) - t*(2 : ℤ)^( m+3) := by ring
      rw [this]
      have hdiv_t : (2 : ℤ)^(m+2) ∣ t * (2 : ℤ)^(m+3) := by
        rw [pow_succ]
        use t*2
        ring
      exact dvd_sub hdiv_xsq hdiv_t
    have h4 : ¬ (2 : ℤ)^(m+3) ∣ a (2^(m+1)) - 1 := by
      intro hdiv_sum2
      have hx2_sub_one : (2 : ℤ)^(m+3) ∣ x^2 - 1 := by
        have h_add : (2 : ℤ)^(m+3) ∣ (x^2 - a (2^(m+1))) + (a (2^(m+1)) - 1) := dvd_add hdiv_copy hdiv_sum2
        have : (x^2 - a (2^(m+1))) + (a (2^(m+1)) - 1) = x^2 - 1 := by ring
        rw [this] at h_add
        exact h_add
      rcases (padicValInt_dvd_iff (n := m+3) (a := x^2 - 1)).mp hx2_sub_one with (hzero | hle)
      ·
        have : padicValInt 2 (x^2 - 1) = 0 := by simpa [hzero] using padicValInt.zero 2
        rw [hpad_xsq] at this
        omega
      ·
        rw [hpad_xsq] at hle
        omega
    have hpos' : a (2^(m+1)) - 1 ≠ 0 := by
      intro hzero
      have : (2 : ℤ)^(m+3) ∣ a (2^(m+1)) - 1 := by
        rw [hzero]
        exact dvd_zero _
      exact h4 this
    rcases (padicValInt_dvd_iff (n := m+2) (a := a (2^(m+1)) - 1)).mp h2 with (hzero | hle2)
    · exact absurd hzero hpos'
    · have hnotle3 : ¬ m+3 ≤ padicValInt 2 (a (2^(m+1)) - 1) := by
        intro hle3
        have : (2 : ℤ)^( m+3) ∣ a (2^(m+1)) - 1 :=
          (padicValInt_dvd_iff (n := m+3) (a := a (2^(m+1)) -1)).mpr (Or.inr hle3)
        exact h4 this
      have hlt : padicValInt 2 (a (2^(m+1)) - 1) < m+3 := Nat.lt_of_not_ge hnotle3
      exact Nat.eq_of_le_of_lt_succ hle2 hlt

@[blueprint
  (statement :=                                                                        )]
lemma b_val (k : ℕ) (hk : 1 ≤ k) : padicValInt 2 (b (2 ^ k)) = k + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Nat.le_induction ?base (fun m hm h_ih => ?_) k hk
  ·
    have hb2 : b 2 = 4 := by
      unfold b
      have hb1 : b 1 = 1 := by
        unfold b
        have hb0 : b 0 = 0 := rfl
        rw [hb0]
        norm_num
      rw [hb1]
      norm_num
    have h_pow : (2 ^ 1 : ℕ) = 2 := by norm_num
    rw [h_pow]
    rw [hb2]
    have h4val : padicValInt 2 (4 : ℤ) = 2 := by
      have h2 : padicValInt 2 (2 : ℤ) = 1 := by
        simpa using padicValInt.self (by norm_num : 1 < (2 : ℕ))
      have h_mul : padicValInt 2 ((2 : ℤ) * (2 : ℤ)) = padicValInt 2 (2 : ℤ) + 1 := by
        simpa using padicValInt_mul_eq_succ (p := 2) (2 : ℤ) (by norm_num : (2 : ℤ) ≠ 0)
      calc
        padicValInt 2 (4 : ℤ) = padicValInt 2 ((2 : ℤ)*2) := by norm_num
        _ = padicValInt 2 (2 : ℤ) + 1 := by simpa using h_mul
        _ = 1 + 1 := by rw [h2]
        _ = 2 := by norm_num
    rw [h4val]
  ·
    set n := (2 : ℕ) ^ m with hn
    have h_pow : (2 ^ (m+1) : ℕ) = 2 * n := by
      dsimp [n]
      ring
    rw [h_pow]
    rw [show ((m : ℕ)+1)+1 = m+2 by omega]

    rcases b_2n_congruence n with ⟨C, hC⟩

    set x := b n with hx
    set A := a n with hA
    have hC' : b (2*n) = (A + 1) * x + C * x ^ 2 := by
      rw [hC]
      ring

    have hx_val : padicValInt 2 x = m + 1 := by
      rw [hx]

      have : n = (2 : ℕ) ^ m := rfl
      rw [this]
      exact h_ih

    have hA_val_sub : padicValInt 2 (A - 1) = m + 1 := by
      rw [hA]
      have : n = (2 : ℕ) ^ m := rfl
      rw [this]
      exact a_val m hm

    have hm2 : 2 ≤ m + 1 := by omega
    have h4dvd : (4 : ℤ) ∣ A - 1 := by
      have h := (padicValInt_dvd_iff (p := 2) (n := 2) (a := A - 1)).mpr (Or.inr (by
        rw [hA_val_sub]
        exact hm2))

      simpa [show (2 : ℤ)^2 = (4 : ℤ) by norm_num] using h
    rcases h4dvd with ⟨t, ht⟩

    have hA_add1 : A + 1 = 2*(2*t + 1) := by
      linarith
    have hA_add1_val : padicValInt 2 (A + 1) = 1 := by
      rw [hA_add1]

      have h2t1_ne_zero : (2*t + 1 : ℤ) ≠ 0 := by omega
      have h_not_dvd : ¬ (2 : ℤ) ∣ (2*t + 1) := by
        intro hdvd
        have h2t : (2 : ℤ) ∣ (2*t : ℤ) := by use t
        have h1 : (2 : ℤ) ∣ (1 : ℤ) := by
          have := dvd_sub hdvd h2t
          simpa [add_sub_cancel_left] using this
        norm_num at h1
      have h := padicValInt_mul_eq_succ (p := 2) (2*t+1) h2t1_ne_zero
      have h' : padicValInt 2 (2*(2*t+1)) = padicValInt 2 (2*t+1) + 1 := by
        simpa [mul_comm] using h
      rw [h']
      rw [padicValInt.eq_zero_of_not_dvd h_not_dvd]

    have hx_ne_zero : x ≠ 0 := by
      intro hzero
      rw [hzero, padicValInt.zero] at hx_val
      omega
    have hA_add1_ne_zero : A + 1 ≠ 0 := by
      intro hzero
      rw [hzero, padicValInt.zero] at hA_add1_val
      norm_num at hA_add1_val
    have hprod_val : padicValInt 2 ((A + 1) * x) = m + 2 := by
      rw [padicValInt.mul hA_add1_ne_zero hx_ne_zero]
      rw [hA_add1_val, hx_val]
      omega

    by_cases hCzero : C = 0
    ·
      rw [hCzero, zero_mul, add_zero] at hC'

      rw [hC']
      rw [hprod_val]
    ·
      have hx_sq_ne_zero : x^2 ≠ 0 := pow_ne_zero 2 hx_ne_zero
      have hy_val : padicValInt 2 (C * x^2) ≥ 2*(m+1) := by
        have hC_mul : padicValInt 2 (C * x^2) = padicValInt 2 C + padicValInt 2 (x^2) :=
          padicValInt.mul hCzero hx_sq_ne_zero
        rw [hC_mul]
        have hx_sq_val : padicValInt 2 (x^2) = 2 * padicValInt 2 x := by
          rw [pow_two]
          rw [padicValInt.mul hx_ne_zero hx_ne_zero, hx_val]
          ring
        rw [hx_sq_val]
        rw [hx_val]

        exact Nat.le_add_left (2*(m+1)) (padicValInt 2 C)

      have hdiv_prod_m2 : (2 : ℤ)^(m+2) ∣ (A+1)*x := by
        have := (padicValInt_dvd_iff (p := 2) (n := m+2) (a := (A+1)*x)).mpr (Or.inr (by
          rw [hprod_val]))
        simpa using this
      have hdiv_Cx2_m2 : (2 : ℤ)^(m+2) ∣ C*x^2 := by
        have hle : m+2 ≤ padicValInt 2 (C*x^2) := by
          have : 2*(m+1) = 2*m+2 := by omega
          rw [this] at hy_val
          omega
        have := (padicValInt_dvd_iff (p := 2) (n := m+2) (a := C*x^2)).mpr (Or.inr hle)
        simpa using this
      have hsum_div_m2 : (2 : ℤ)^(m+2) ∣ b (2*n) := by
        rw [hC']
        apply dvd_add hdiv_prod_m2 hdiv_Cx2_m2
      have hy_val' : m+3 ≤ padicValInt 2 (C*x^2) := by
        have : 2*(m+1) = 2*m+2 := by omega
        rw [this] at hy_val
        omega
      have hdiv_Cx2_m3 : (2 : ℤ)^(m+3) ∣ C*x^2 := by
        have := (padicValInt_dvd_iff (p := 2) (n := m+3) (a := C*x^2)).mpr (Or.inr hy_val')
        simpa using this
      have hnotdiv3 : ¬ (2 : ℤ)^(m+3) ∣ b (2*n) := by
        intro h
        have hdiv_prod_m3 : (2 : ℤ)^(m+3) ∣ (A+1)*x := by
          rw [hC'] at h
          have hdiff : (2 : ℤ)^(m+3) ∣ ((A+1)*x + C*x^2) - C*x^2 :=
            dvd_sub h hdiv_Cx2_m3
          simpa [add_sub_cancel_right] using hdiff
        have h := (padicValInt_dvd_iff (p := 2) (n := m+3) (a := (A+1)*x)).mp hdiv_prod_m3
        rcases h with (hzero | hle)
        · rw [hzero, padicValInt.zero] at hprod_val
          omega
        · rw [hprod_val] at hle
          omega
      have hb_val : padicValInt 2 (b (2*n)) = m+2 := by
        have hle2 : m+2 ≤ padicValInt 2 (b (2*n)) := by
          have := (padicValInt_dvd_iff (p := 2) (n := m+2) (a := b (2*n))).mp hsum_div_m2
          rcases this with (hzero | hle)
          ·
            exfalso
            apply hnotdiv3
            rw [hzero]
            simp
          · exact hle
        have hlt3 : padicValInt 2 (b (2*n)) < m+3 := by
          by_contra! hge
          have hdiv3 : (2 : ℤ)^(m+3) ∣ b (2*n) := by
            have := (padicValInt_dvd_iff (p := 2) (n := m+3) (a := b (2*n))).mpr (Or.inr hge)
            simpa using this
          exact hnotdiv3 hdiv3
        omega
      rw [hb_val]

@[blueprint
  (statement :=                                                                                         )]
lemma diff_val (k : ℕ) (hk : 1 ≤ k) : padicValInt 2 (b (2 ^ (k+1)) - 2 * b (2 ^ k)) = 2*k + 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := 2 ^ k with hn
  have h2n : (2 : ℕ)^(k+1) = 2*n := by
    rw [pow_succ', hn]
  rw [h2n]
  rcases C_even n with ⟨C', hC'⟩
  have h_expr : b (2*n) - 2*b n = b n * (a n - 1) + 2 * C' * (b n)^2 := by
    rw [hC']
    ring
  rw [h_expr]
  set q := b n * (a n - 1) with hq_def
  set r := 2 * C' * (b n)^2 with hr_def
  have hb_val : padicValInt 2 (b n) = k+1 := b_val k hk
  have ha_val : padicValInt 2 (a n - 1) = k+1 := a_val k hk
  have hb_ne_zero : b n ≠ 0 := by
    intro hzero
    rw [hzero, padicValInt.zero] at hb_val
    omega
  have ha_ne_zero : a n - 1 ≠ 0 := by
    intro hzero
    rw [hzero, padicValInt.zero] at ha_val
    omega
  have hq_ne_zero : q ≠ 0 := by
    rw [hq_def]
    exact mul_ne_zero hb_ne_zero ha_ne_zero
  have hq_val : padicValInt 2 q = 2*k+2 := by
    rw [hq_def]
    rw [padicValInt.mul hb_ne_zero ha_ne_zero, hb_val, ha_val]
    ring
  by_cases hr : r = 0
  ·
    rw [hr, add_zero]
    rw [hq_val]
  ·
    have hC'_ne_zero : C' ≠ 0 := by
      intro hzero
      apply hr
      rw [hr_def, hzero]
      ring
    have hb_sq_ne_zero : (b n)^2 ≠ 0 := by
      exact pow_ne_zero 2 hb_ne_zero
    have hmid_ne_zero : C' * (b n)^2 ≠ 0 := by
      exact mul_ne_zero hC'_ne_zero hb_sq_ne_zero
    have h2_val : padicValInt 2 (2 : ℤ) = 1 := by
      have := padicValInt.self (by norm_num : (1 : ℕ) < 2)
      simpa using this
    have hb_sq_val : padicValInt 2 ((b n)^2) = 2*(k+1) := by
      calc
        padicValInt 2 ((b n)^2) = padicValInt 2 (b n * b n) := by ring
        _ = padicValInt 2 (b n) + padicValInt 2 (b n) := by rw [padicValInt.mul hb_ne_zero hb_ne_zero]
        _ = (k+1) + (k+1) := by rw [hb_val]
        _ = 2*(k+1) := by ring
    have hC'prod_val : padicValInt 2 (C' * (b n)^2) = padicValInt 2 C' + 2*(k+1) := by
      rw [padicValInt.mul hC'_ne_zero hb_sq_ne_zero, hb_sq_val]
    have hr_val : padicValInt 2 r = padicValInt 2 C' + 2*k + 3 := by
      rw [hr_def]
      have htemp : 2 * C' * (b n)^2 = 2 * (C' * (b n)^2) := by ring
      rw [htemp]
      have h2_ne_zero : (2 : ℤ) ≠ 0 := by norm_num
      rw [padicValInt.mul h2_ne_zero hmid_ne_zero, h2_val, hC'prod_val]
      ring
    have h_lt_int : padicValInt 2 q < padicValInt 2 r := by
      rw [hq_val, hr_val]
      omega
    have hval_rat : padicValRat 2 (q : ℚ) < padicValRat 2 (r : ℚ) := by
      rw [padicValRat.of_int, padicValRat.of_int]
      exact Nat.cast_lt.mpr h_lt_int
    have hqr : (q : ℚ) + (r : ℚ) ≠ 0 := by
      intro hzero
      have h_eq : (q : ℚ) = -(r : ℚ) := by linarith
      have hval_q : padicValRat 2 (q : ℚ) = padicValRat 2 (r : ℚ) := by
        calc
          padicValRat 2 (q : ℚ) = padicValRat 2 (-(r : ℚ)) := by rw [h_eq]
          _ = padicValRat 2 (r : ℚ) := by rw [padicValRat.neg]
      linarith
    have h_padicRat : padicValRat 2 ((q : ℚ) + (r : ℚ)) = padicValRat 2 (q : ℚ) :=
      padicValRat.add_eq_of_lt hqr (by exact_mod_cast hq_ne_zero) (by exact_mod_cast hr) hval_rat
    have h_main_int : padicValInt 2 (q + r) = padicValInt 2 q := by
      apply (Nat.cast_inj (R := ℤ)).mp
      calc
        (padicValInt 2 (q + r) : ℤ) = padicValRat 2 ((q + r : ℤ) : ℚ) := by rw [padicValRat.of_int]
        _ = padicValRat 2 ((q : ℚ) + (r : ℚ)) := by simp
        _ = padicValRat 2 (q : ℚ) := h_padicRat
        _ = (padicValInt 2 q : ℤ) := by rw [padicValRat.of_int]
    rw [h_main_int, hq_val]

@[blueprint
  (statement :=                                                                                        )]
lemma padicValInt_two_dvd_iff (x : ℤ) (hx : x ≠ 0) (n : ℕ) : (2 : ℤ)^n ∣ x ↔ n ≤ padicValInt 2 x := by
  have h2 : (2 : ℕ) ≠ 1 := by norm_num
  simpa [hx] using padicValInt_dvd_iff_of_ne_one (p := 2) h2 n x

@[blueprint
  (statement :=                                                                           )]
lemma diff_ne_zero (k : ℕ) (hk : 1 ≤ k) : b (2 ^ (k+1)) - 2 * b (2 ^ k) ≠ 0 := by
  intro hzero
  have hv := diff_val k hk
  rw [hzero] at hv
  have hzero_val : padicValInt 2 (0 : ℤ) = 0 := by simp
  rw [hzero_val] at hv
  omega

@[blueprint
  (statement :=

                             )]
theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by
  have hdiff_ne_zero := diff_ne_zero k hk
  have hv := diff_val k hk
  have hdvd : (2 : ℤ) ^ (2*k+2) ∣ b (2 ^ (k+1)) - 2 * b (2 ^ k) := by
    rw [← hv]
    exact padicValInt_dvd (p := 2) _
  have hnot : ¬ (2 : ℤ) ^ (2*k+3) ∣ b (2 ^ (k+1)) - 2 * b (2 ^ k) := by
    rw [padicValInt_two_dvd_iff _ hdiff_ne_zero (2*k+3)]
    rw [hv]
    omega
  exact ⟨hdvd, hnot⟩
