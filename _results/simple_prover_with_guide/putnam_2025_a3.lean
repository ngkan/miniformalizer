import Mathlib

def b : ℕ → ℤ
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) -2 * b (2 ^ k))) := by

  set c : ℕ → ℕ → ℤ := λ n k => b (n + 2 ^ k) - b n with hc
  set d : ℕ → ℕ → ℤ := λ n k => b (n + 2 ^ (k + 1)) -2 * b (n + 2 ^ k) + b n with hd

  have hb_succ_diff (m : ℕ) : b (m + 1) - b m = 2 * (b m) ^ 2 + 1 := by
    dsimp [b]
    ring
  have hb_succ_eq (m : ℕ) : b (m + 1) = b m + 2 * (b m)^2 + 1 := by
    linarith [hb_succ_diff m]

  have hb_mod2 (i : ℕ) : b i ≡ (i : ℤ) [ZMOD 2] := by
    induction' i with i ih
    · norm_num [b]
    · rw [b]
      have h2 : (2 : ℤ) ≡ 0 [ZMOD 2] := by norm_num
      have h_sq : (2*(b i)^2) ≡ 0 [ZMOD 2] := by
        simpa [zero_mul] using h2.mul (Int.ModEq.refl ((b i)^2))
      calc
        (2*(b i)^2 + b i + 1) = (2*(b i)^2) + (b i + 1) := by ring
        _ ≡ 0 + ((i : ℤ) + 1) [ZMOD 2] := h_sq.add (ih.add_right 1)
        _ = ((i+1 : ℕ) : ℤ) := by simp

  have h_sum_four (i : ℕ) : (b i + b (i+1) + b (i+2) + b (i+3)) % 2 =0 := by
    have h_mod_eq : b i + b (i+1) + b (i+2) + b (i+3) ≡ 0 [ZMOD 2] := by
      have h1 := hb_mod2 i
      have h2 := hb_mod2 (i+1)
      have h3 := hb_mod2 (i+2)
      have h4 := hb_mod2 (i+3)
      calc
        b i + b (i+1) + b (i+2) + b (i+3) ≡ (i : ℤ) + (i+1 : ℤ) + (i+2 : ℤ) + (i+3 : ℤ) [ZMOD 2] := by
          simpa [add_assoc] using h1.add (h2.add (h3.add h4))
        _ = 4*i + 6 := by ring
        _ ≡ 0 [ZMOD 2] := by
          have h4' : (4 : ℤ) ≡0 [ZMOD 2] := by norm_num
          have h6 : (6 : ℤ) ≡0 [ZMOD 2] := by norm_num
          simpa using (h4'.mul (Int.ModEq.refl (i : ℤ))).add h6
    have h_dvd' : (2 : ℤ) ∣ 0 - (b i + b (i+1) + b (i+2) + b (i+3)) := (Int.modEq_iff_dvd.mp h_mod_eq)
    have h_dvd : (2 : ℤ) ∣ b i + b (i+1) + b (i+2) + b (i+3) := by
      rcases h_dvd' with ⟨k_val, hk⟩
      use -k_val
      linarith
    exact Int.emod_eq_zero_of_dvd h_dvd

  have h_sum_range_4 (f : ℕ → ℤ) (n : ℕ) : (∑ i ∈ Finset.range 4, f (n + i)) = f n + f (n+1) + f (n+2) + f (n+3) := by
    simp [Finset.sum_range_succ]

  have h_sum_b_mod2 (n L : ℕ) (hL : 4 ∣ L) : (∑ i ∈ Finset.range L, b (n + i)) % 2 = 0 := by
    rcases hL with ⟨t, ht⟩
    have h : ∀ t : ℕ, (∑ i ∈ Finset.range (4*t), b (n + i)) % 2 =0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 4*(t+1) = 4*t + 4 by ring]
        rw [Finset.sum_range_add]
        rw [Int.add_emod]
        have h_sum4 : (∑ i ∈ Finset.range 4, b (n + (4*t + i))) = b (n+4*t) + b (n+4*t+1) + b (n+4*t+2) + b (n+4*t+3) := by
          simpa [add_comm, add_left_comm, add_assoc] using h_sum_range_4 b (n+4*t)
        rw [h_sum4]
        rw [ih, h_sum_four (n + 4*t)]
        norm_num
    rw [ht]
    exact h t

  have hc_diff (n k : ℕ) : c (n + 1) k - c n k = 2 * (c n k)^2 + 4 * (b n) * (c n k) := by
    dsimp [c]
    have h1 := hb_succ_diff (n + 2 ^ k)
    have h2 := hb_succ_diff n
    calc
      (b ((n + 1) + 2 ^ k) - b (n + 1)) - (b (n + 2 ^ k) - b n) =
        ((b (n + 2 ^ k + 1) - b (n + 2 ^ k)) - (b (n + 1) - b n)) := by ring
      _ = (2 * (b (n + 2 ^ k)) ^ 2 + 1) - (2 * (b n) ^2 + 1) := by rw [h1, h2]
      _ = 2 * ((b (n + 2 ^ k))^2 - (b n)^2) := by ring
      _ = 2 * ((b (n + 2 ^ k) - b n) * (b (n + 2 ^ k) + b n)) := by ring
      _ = 2 * (b (n + 2 ^ k) - b n) * (b (n + 2 ^ k) + b n) := by ring
      _ = 2 * (c n k) * ((c n k) + 2 * (b n)) := by
        dsimp [c]
        ring
      _ = 2 * (c n k)^2 + 4 * (b n) * (c n k) := by ring

  have hc_add (n k : ℕ) : c n (k + 1) = c n k + c (n + 2 ^ k) k := by
    dsimp [c]
    have h : n + 2 ^ (k + 1) = (n + 2 ^ k) + 2 ^ k := by ring
    rw [h]
    ring

  have hd_eq_c (n k : ℕ) : d n k = c (n + 2 ^ k) k - c n k := by
    dsimp [d, c]
    ring

  have hc_base (n : ℕ) : (8 : ℤ) ∣ c n 1 - 4 := by
    dsimp [c]
    have h_eq : b (n+2) - b n - 4 = 2 * ((b (n+1))^2 + (b n)^2 -1) := by
      calc
        b (n+2) - b n - 4 = ((b (n+2) - b (n+1)) + (b (n+1) - b n)) - 4 := by ring
        _ = ((2*(b (n+1))^2 +1) + (2*(b n)^2 +1)) - 4 := by rw [hb_succ_diff, hb_succ_diff]
        _ = 2*((b (n+1))^2 + (b n)^2) -2 := by ring
        _ = 2*((b (n+1))^2 + (b n)^2 - 1) := by ring
    rw [h_eq]
    have hX : 4 ∣ ((b (n+1))^2 + (b n)^2 - 1) := by
      set x := b n with hx
      have hx_sq : b (n+1) = 2*x^2 + x + 1 := by
        dsimp [x, b]
      rw [hx_sq]
      have h_expr : (2*x^2 + x +1)^2 + x^2 - 1 = 2 * x * (2*x^3 + 2*x^2 + 3*x + 1) := by ring
      rw [h_expr]
      rcases Int.emod_two_eq_zero_or_one x with (hx0 | hx1)
      ·
        have hx_even : 2 ∣ x := Int.dvd_of_emod_eq_zero hx0
        have h2 : 2 ∣ x * (2*x^3 + 2*x^2 + 3*x + 1) := dvd_mul_of_dvd_left hx_even _
        rcases h2 with ⟨k_val, hk⟩
        use k_val
        calc
          2 * x * (2*x^3 + 2*x^2 + 3*x + 1) = 2 * (x * (2*x^3 + 2*x^2 + 3*x + 1)) := by ring
          _ = 2 * (2 * k_val) := by rw [hk]
          _ = 4 * k_val := by ring
      ·
        have hx_odd : 2 ∣ x -1 := by
          have h' : (x - 1) % 2 =0 := by
            calc
              (x - 1) % 2 = (x % 2 - 1 % 2) % 2 := by rw [Int.sub_emod]
              _ = (1 - 1) % 2 := by rw [hx1, show (1 : ℤ) % 2 = 1 by norm_num]
              _ = 0 := by norm_num
          exact Int.dvd_of_emod_eq_zero h'
        have h_odd2 : 2 ∣ (2*x^3 + 2*x^2 + 3*x + 1) := by
          have h_expr2 : 2*x^3 + 2*x^2 + 3*x + 1 = (x - 1) + 2*(x^3 + x^2 + x + 1) := by ring
          rw [h_expr2]
          apply dvd_add hx_odd
          exact dvd_mul_of_dvd_left (dvd_refl 2) _
        have h2 : 2 ∣ x * (2*x^3 + 2*x^2 + 3*x + 1) := dvd_mul_of_dvd_right h_odd2 _
        rcases h2 with ⟨k_val, hk⟩
        use k_val
        calc
          2 * x * (2*x^3 + 2*x^2 + 3*x + 1) = 2 * (x * (2*x^3 + 2*x^2 + 3*x + 1)) := by ring
          _ = 2 * (2 * k_val) := by rw [hk]
          _ = 4 * k_val := by ring
    rcases hX with ⟨t, ht⟩
    use t
    calc
      2 * ((b (n+1)) ^ 2 + (b n)^2 - 1) = 2 * (4 * t) := by rw [ht]
      _ = 8 * t := by ring

  have hc_mod (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : (2 : ℤ)^(k+2) ∣ c n k - (2 : ℤ)^(k+1) := by
    refine Nat.le_induction (by
      intro n
      rw [show (2 : ℤ)^(1+2) = 8 by norm_num, show (2 : ℤ)^(1+1) = 4 by norm_num]
      exact hc_base n
    ) (λ m hm h_ih => ?_) k hk n
    intro n
    have hc_add_eq : c n (m+1) = c n m + c (n + 2 ^ m) m := hc_add n m
    rw [hc_add_eq]
    have hc_dvd (i : ℕ) : (2 : ℤ)^(m+1) ∣ c i m := by
      rcases h_ih i with ⟨t, ht⟩
      use 1 + 2*t
      calc
        c i m = (2 : ℤ)^(m+1) + (2 : ℤ)^(m+2) * t := by linarith
        _ = (2 : ℤ)^(m+1) * (1 + 2*t) := by ring
    have hc_diff_div (i : ℕ) : (2 : ℤ)^(m+3) ∣ c (i+1) m - c i m := by
      rw [hc_diff i m]
      rcases hc_dvd i with ⟨u, hu⟩
      have h_dvd1 : (2 : ℤ)^(m+3) ∣ 2 * (c i m)^2 := by
        rw [hu]
        have hp : (2 : ℤ)^(m+3) ∣ (2 : ℤ)^(2*m+3) :=
          pow_dvd_pow (2 : ℤ) (by omega : m+3 ≤ 2*m+3)
        have h_expr : 2 * (((2 : ℤ)^(m+1) * u)^2) = (2 : ℤ)^(2*m+3) * u^2 := by ring
        rw [h_expr]
        exact dvd_mul_of_dvd_left hp _
      have h_dvd2 : (2 : ℤ)^(m+3) ∣ 4 * (b i) * (c i m) := by
        rw [hu]
        use b i * u
        ring
      exact dvd_add h_dvd1 h_dvd2
    have hc_mod_pow3 (t : ℕ) : (2 : ℤ)^(m+3) ∣ c (n + t) m - c n m := by
      induction' t with t ih
      · simp
      · have : n + (t+1) = (n + t) + 1 := by ring
        rw [this]
        have hsum : c ((n + t) + 1) m - c n m = (c ((n + t) + 1) m - c (n + t) m) + (c (n + t) m - c n m) := by ring
        rw [hsum]
        exact dvd_add (hc_diff_div (n + t)) ih
    have hc_shift_mod : (2 : ℤ)^(m+3) ∣ c (n + 2 ^ m) m - c n m := hc_mod_pow3 (2 ^ m)
    rcases hc_shift_mod with ⟨s, hs⟩
    have h_eq_shift : c (n + 2 ^ m) m = c n m + (2 : ℤ)^(m+3) * s := by linarith
    rcases h_ih n with ⟨t, ht⟩
    use t + s
    calc
      (c n m + c (n + 2 ^ m) m) - (2 : ℤ)^(m+2) =
          (c n m + (c n m + (2 : ℤ)^(m+3) * s)) - (2 : ℤ)^(m+2) := by rw [h_eq_shift]
      _ = 2 * c n m + (2 : ℤ)^(m+3) * s - (2 : ℤ)^(m+2) := by ring
      _ = 2 * (c n m - (2 : ℤ)^(m+1)) + (2 : ℤ)^(m+3) * s := by ring
      _ = 2 * ((2 : ℤ)^(m+2) * t) + (2 : ℤ)^(m+3) * s := by rw [ht]
      _ = (2 : ℤ)^(m+3) * t + (2 : ℤ)^(m+3) * s := by ring
      _ = (2 : ℤ)^(m+3) * (t + s) := by ring

  have hd_diff (n k : ℕ) : d (n+1) k - d n k = 4 * c n k * c (n + 2 ^ k) k + 4 * b n * d n k + 4 * c n k * d n k + 2 * (d n k)^2 := by
    dsimp [d, c]
    set A := b (n + 2 ^ (k+1))
    set B := b (n + 2 ^ k)
    set C := b n
    have hA' : b ((n+1) + 2 ^ (k+1)) = 2*A^2 + A + 1 := by
      dsimp [A]
      calc
        b ((n+1) + 2 ^ (k+1)) = b ((n + 2 ^ (k+1)) + 1) := by ring
        _ = b (n + 2 ^ (k+1)) + 2*(b (n + 2 ^ (k+1)))^2 + 1 := by rw [hb_succ_eq]
        _ = A + 2*A^2 + 1 := rfl
        _ = 2*A^2 + A + 1 := by ring
    have hB' : b ((n+1) + 2 ^ k) = 2*B^2 + B + 1 := by
      dsimp [B]
      calc
        b ((n+1) + 2 ^ k) = b ((n + 2 ^ k) + 1) := by ring
        _ = b (n + 2 ^ k) + 2*(b (n +2 ^ k))^2 + 1 := by rw [hb_succ_eq]
        _ = B + 2*B^2 + 1 := rfl
        _ = 2*B^2 + B + 1 := by ring
    have hC' : b (n+1) = 2*C^2 + C + 1 := by
      calc
        b (n+1) = b n + 2*(b n)^2 + 1 := by rw [hb_succ_eq]
        _ = C + 2*C^2 + 1 := rfl
        _ = 2*C^2 + C + 1 := by ring
    rw [hA', hB', hC']
    dsimp [A, B, C]
    ring

  have hd_relation (n k : ℕ) : d n (k + 1) = d n k + 2 * d (n + 2 ^ k) k + d (n + 2 ^ (k+1)) k := by
    dsimp [d]
    ring_nf

  have hd_mod (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : (2 : ℤ)^(2*k+3) ∣ d n k - (2 : ℤ)^(2*k+2) := by
    refine Nat.le_induction ?base ?step k hk n
    ·
      intro n
      have hbase0 : (32 : ℤ) ∣ d 0 1 - 16 := by
        unfold d
        norm_num [b]
      induction' n with n ih
      · exact hbase0
      · have h_diff_div : (32 : ℤ) ∣ d (n+1) 1 - d n 1 := by
          rw [hd_diff n 1]
          have hc1 := hc_mod 1 (by omega) n
          have hc2 := hc_mod 1 (by omega) (n+2)
          rcases hc1 with ⟨a, ha⟩
          rcases hc2 with ⟨b', hb'⟩
          rcases ih with ⟨e, he⟩

          have ha' : c n 1 - 4 = 8*a := by
            simpa [show (2 : ℤ)^(1+1) = 4 by norm_num, show (2 : ℤ)^(1+2) = 8 by norm_num] using ha
          have hb'' : c (n+2) 1 - 4 = 8*b' := by
            simpa [show (2 : ℤ)^(1+1) = 4 by norm_num, show (2 : ℤ)^(1+2) = 8 by norm_num] using hb'
          have he' : d n 1 - 16 = 32*e := by
            simpa [show (2 : ℤ)^(2*1+2) = 16 by norm_num, show (2 : ℤ)^(2*1+3) = 32 by norm_num] using he
          have hc1_eq : c n 1 = 4 + 8*a := by linarith
          have hc2_eq : c (n+2) 1 = 4 + 8*b' := by linarith
          have hd_eq : d n 1 = 16 + 32*e := by linarith

          norm_num
          rw [hc1_eq, hc2_eq, hd_eq]
          use 26 + 20*a + 4*b' + 8*a*b' + 2*(b n) + 4*(b n)*e + 80*e + 32*a*e + 64*e^2
          ring
        have h : d (n+1) 1 - 16 = (d (n+1) 1 - d n 1) + (d n 1 - 16) := by ring

        have ih' : (32 : ℤ) ∣ d n 1 - 16 := by
          simpa [show (2 : ℤ)^(2*1+2) = 16 by norm_num, show (2 : ℤ)^(2*1+3) = 32 by norm_num] using ih
        have h_goal : (2 : ℤ)^(2*1+3) ∣ d (n+1) 1 - (2 : ℤ)^(2*1+2) := by
          simpa [show (2 : ℤ)^(2*1+2) = 16 by norm_num, show (2 : ℤ)^(2*1+3) = 32 by norm_num] using (dvd_add h_diff_div ih')
        exact h_goal
    ·
      intro m hm h_ih

      intro n
      set P := (2 : ℤ)^(2*m+2) with hP
      set Q := (2 : ℤ)^(2*m+3) with hQ
      set R := (2 : ℤ)^(2*m+4) with hR
      set S := (2 : ℤ)^(2*m+5) with hS
      have hR_eq : R = 4*P := by
        rw [hP, hR]
        have h_exp : 2*m+4 = (2*m+2) + 2 := by omega
        rw [h_exp, pow_add]
        norm_num
        ring
      have hS_eq : S = 2*R := by
        rw [hR, hS]
        have h_exp : 2*m+5 = (2*m+4) + 1 := by omega
        rw [h_exp, pow_add, pow_one]
        ring
      have hS_eq' : S = 4*Q := by
        rw [hQ, hS]
        have h_exp : 2*m+5 = (2*m+3) + 2 := by omega
        rw [h_exp, pow_add]
        norm_num
        ring

      have h_sum_even (j : ℕ) : (2 : ℤ) ∣ (∑ i ∈ Finset.range (2^(m+1)), (1 + b (j + i))) := by
        have h_sum1 : (2 : ℤ) ∣ (∑ i ∈ Finset.range (2^(m+1)), (1 : ℤ)) := by
          have h_len : 2 ∣ (2^(m+1) : ℤ) := by
            rw [show (2^(m+1) : ℤ) = (2 : ℤ)^(m+1) by simp]
            exact pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ m+1)
          simp [Finset.sum_const, h_len]
        have h_sum_b : (2 : ℤ) ∣ (∑ i ∈ Finset.range (2^(m+1)), b (j + i)) := by
          apply Int.dvd_of_emod_eq_zero
          refine h_sum_b_mod2 j (2^(m+1)) ?_
          have : 2 ≤ m+1 := by omega
          have h4 : (4 : ℕ) = 2^2 := by norm_num
          rw [h4]
          exact Nat.pow_dvd_pow 2 this
        rw [Finset.sum_add_distrib]
        exact dvd_add h_sum1 h_sum_b

      have hd_diff_mod_S (i : ℕ) : d (i+1) m - d i m ≡ R*(1 + b i) [ZMOD S] := by
        rw [hd_diff i m]
        have hc_i := hc_mod m hm i
        have hc_i2 := hc_mod m hm (i + 2 ^ m)
        have hd_i := h_ih i
        rcases hc_i with ⟨a, ha⟩
        rcases hc_i2 with ⟨a', ha'⟩
        rcases hd_i with ⟨e, he⟩
        set p := (2 : ℤ)^(m+1) with hp
        set r := (2 : ℤ)^m with hr
        have hp_eq : p = 2*r := by
          rw [hp, hr, pow_succ]; ring
        have hP_eq : P = 4*r^2 := by
          rw [hP, hr]
          have h_exp : 2*m+2 = (2*m) + 2 := by omega
          rw [h_exp, pow_add]
          have h_sq : (2 : ℤ)^(2*m) = r^2 := by
            rw [hr, ← pow_mul 2 m 2, mul_comm]
          rw [h_sq]
          norm_num
          ring
        have hR_eq' : R = 16*r^2 := by
          rw [hR, hr]
          have h_exp : 2*m+4 = (2*m) + 4 := by omega
          rw [h_exp, pow_add]
          have h_sq : (2 : ℤ)^(2*m) = r^2 := by
            rw [hr, ← pow_mul 2 m 2, mul_comm]
          rw [h_sq]
          norm_num
          ring
        have hS_eq'' : S = 32*r^2 := by
          rw [hS, hr]
          have h_exp : 2*m+5 = (2*m) + 5 := by omega
          rw [h_exp, pow_add]
          have h_sq : (2 : ℤ)^(2*m) = r^2 := by
            rw [hr, ← pow_mul 2 m 2, mul_comm]
          rw [h_sq]
          norm_num
          ring

        have hq_eq' : (2 : ℤ)^(m+2) = 4*r := by
          rw [hr]
          have h_exp : m+2 = m + 2 := by omega
          rw [h_exp, pow_add]
          norm_num
          ring
        have hc_i_eq : c i m = 2*r + (4*r)*a := by
          rw [hq_eq'] at ha
          linarith [ha, hp_eq]
        have hc_i2_eq : c (i + 2 ^ m) m = 2*r + (4*r)*a' := by
          rw [hq_eq'] at ha'
          linarith [ha', hp_eq]
        have hd_i_eq : d i m = 4*r^2 + (8*r^2)*e := by

          rw [hP_eq] at he
          have hQ_eq_r : Q = 8*r^2 := by
            rw [hQ, hr]; ring
          rw [hQ_eq_r] at he
          linarith
        rw [hc_i_eq, hc_i2_eq, hd_i_eq]
        rw [hR_eq', hS_eq'']
        rw [Int.modEq_iff_dvd]

        have h_expr : (16*r^2)*(1 + b i) - (4*(2*r + 4*r*a)*(2*r + 4*r*a') + 4*(b i)*(4*r^2 + 8*r^2*e) + 4*(2*r + 4*r*a)*(4*r^2 + 8*r^2*e) + 2*(4*r^2 + 8*r^2*e)^2) =
            -( (4*(2*r + 4*r*a)*(2*r + 4*r*a') - 16*r^2) + (4*(b i)*(4*r^2 + 8*r^2*e) - 16*r^2*(b i)) + 4*(2*r + 4*r*a)*(4*r^2 + 8*r^2*e) + 2*(4*r^2 + 8*r^2*e)^2) := by
          ring
        rw [h_expr]

        have h1 : 32*r^2 ∣ 4*(2*r + 4*r*a)*(2*r + 4*r*a') - 16*r^2 := by
          use (a + a' + 2*a*a')
          ring
        have h2 : 32*r^2 ∣ 4*(b i)*(4*r^2 + 8*r^2*e) - 16*r^2*(b i) := by
          use ((b i)*e)
          ring
        have h3 : 32*r^2 ∣ 4*(2*r + 4*r*a)*(4*r^2 + 8*r^2*e) := by
          use ((1 + 2*a)*(1 + 2*e)*r)
          ring
        have h4 : 32*r^2 ∣ 2*(4*r^2 + 8*r^2*e)^2 := by
          use ((1 + 2*e)^2 * r^2)
          ring

        have h12 : 32*r^2 ∣ (4*(2*r + 4*r*a)*(2*r + 4*r*a') - 16*r^2) + (4*(b i)*(4*r^2 + 8*r^2*e) - 16*r^2*(b i)) :=
          dvd_add h1 h2
        have h123 : 32*r^2 ∣ ((4*(2*r + 4*r*a)*(2*r + 4*r*a') - 16*r^2) + (4*(b i)*(4*r^2 + 8*r^2*e) - 16*r^2*(b i))) + 4*(2*r + 4*r*a)*(4*r^2 + 8*r^2*e) :=
          dvd_add h12 h3
        have h1234 : 32*r^2 ∣ (((4*(2*r + 4*r*a)*(2*r + 4*r*a') - 16*r^2) + (4*(b i)*(4*r^2 + 8*r^2*e) - 16*r^2*(b i))) + 4*(2*r + 4*r*a)*(4*r^2 + 8*r^2*e)) + 2*(4*r^2 + 8*r^2*e)^2 :=
          dvd_add h123 h4

        rw [dvd_neg]
        exact h1234

      have hd_sum_mod_S (t : ℕ) : d (n + t) m - d n m ≡ R * (∑ j ∈ Finset.range t, (1 + b (n + j))) [ZMOD S] := by
        induction' t with t ih
        · simp
        · have : n + (t+1) = (n + t) + 1 := by ring
          rw [this]
          have hsum_range : (∑ j ∈ Finset.range (t+1), (1 + b (n + j))) =
              (∑ j ∈ Finset.range t, (1 + b (n + j))) + (1 + b (n + t)) := by
            rw [Finset.sum_range_succ]
          rw [hsum_range]
          have hdiff_eq : d ((n + t) + 1) m - d n m = (d ((n + t) + 1) m - d (n + t) m) + (d (n + t) m - d n m) := by ring
          rw [hdiff_eq]
          have h_first : d ((n + t) + 1) m - d (n + t) m ≡ R*(1 + b (n + t)) [ZMOD S] := hd_diff_mod_S (n + t)
          have h_second : d (n + t) m - d n m ≡ R * (∑ j ∈ Finset.range t, (1 + b (n + j))) [ZMOD S] := ih

          have h_sum_congr : (d ((n + t) + 1) m - d (n + t) m) + (d (n + t) m - d n m) ≡
              R*((∑ j ∈ Finset.range t, (1 + b (n + j))) + (1 + b (n + t))) [ZMOD S] := by
            calc
              (d ((n + t) + 1) m - d (n + t) m) + (d (n + t) m - d n m) ≡
                  R*(1 + b (n + t)) + R * (∑ j ∈ Finset.range t, (1 + b (n + j))) [ZMOD S] := h_first.add h_second
              _ = R * ((∑ j ∈ Finset.range t, (1 + b (n + j))) + (1 + b (n + t))) := by ring
          exact h_sum_congr

      have h_sum_t1 : d (n + 2 ^ m) m - d n m ≡ R * (∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) [ZMOD S] := hd_sum_mod_S (2 ^ m)
      have h_sum_t2 : d (n + 2 ^ (m+1)) m - d n m ≡ R * (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j))) [ZMOD S] := hd_sum_mod_S (2 ^ (m+1))

      rw [hd_relation n m]
      change S ∣ (d n m + 2*d (n + 2 ^ m) m + d (n + 2 ^ (m+1)) m) - R

      have h_target : (d n m + 2*d (n + 2 ^ m) m + d (n + 2 ^ (m+1)) m) - R =
          4*(d n m) - R + 2*(d (n + 2 ^ m) m - d n m) + (d (n + 2 ^ (m+1)) m - d n m) := by ring
      rw [h_target]

      have h_4d_n : 4*(d n m) ≡ R [ZMOD S] := by
        rw [Int.modEq_iff_dvd]
        rcases h_ih n with ⟨e, he⟩
        rw [hR_eq, hS_eq']

        have h_temp : 4*P - 4*(d n m) = (4*Q)*(-e) := by
          nlinarith
        rw [h_temp]
        exact dvd_mul_right _ _

      have hzero : 4*(d n m) - R ≡ 0 [ZMOD S] := by

        calc
          4*(d n m) - R ≡ R - R [ZMOD S] := h_4d_n.sub_right R
          _ = 0 := by ring

      have h_congr : 4*(d n m) - R + 2*(d (n + 2 ^ m) m - d n m) + (d (n + 2 ^ (m+1)) m - d n m) ≡
          R*((∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) * 2 + (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j)))) [ZMOD S] := by

        have h_first : 2*(d (n + 2 ^ m) m - d n m) ≡ 2*(R * (∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j)))) [ZMOD S] :=
          h_sum_t1.mul_left 2

        calc
          4*(d n m) - R + 2*(d (n + 2 ^ m) m - d n m) + (d (n + 2 ^ (m+1)) m - d n m) ≡
              0 + 2*(R * (∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j)))) + (R * (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j)))) [ZMOD S] := by
            exact ((hzero.add h_first).add h_sum_t2)
          _ = R * ((∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) * 2 + (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j)))) := by ring

      rcases h_sum_even n with ⟨u, hu⟩
      have hRHS_div : S ∣ R*(2*(∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) + (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j)))) := by
        rw [hS_eq, hu]
        use ((∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) + u)
        ring

      have hRHS'_div : S ∣ R * ((∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) * 2 + (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j)))) := by
        simpa [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hRHS_div
      have h_dvd_diff : S ∣ (R * ((∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) * 2 + (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j)))) -
          (4*(d n m) - R + 2*(d (n + 2 ^ m) m - d n m) + (d (n + 2 ^ (m+1)) m - d n m))) :=
        Int.modEq_iff_dvd.mp h_congr
      have hLHS_div : S ∣ (4*(d n m) - R + 2*(d (n + 2 ^ m) m - d n m) + (d (n + 2 ^ (m+1)) m - d n m)) := by
        set A := R * ((∑ j ∈ Finset.range (2 ^ m), (1 + b (n + j))) * 2 + (∑ j ∈ Finset.range (2 ^ (m+1)), (1 + b (n + j)))) with hA
        set B := (4*(d n m) - R + 2*(d (n + 2 ^ m) m - d n m) + (d (n + 2 ^ (m+1)) m - d n m)) with hB
        have hA_div : S ∣ A := by
          simpa [hA] using hRHS'_div
        have hAB_diff : S ∣ A - B := by
          simpa [hA, hB] using h_dvd_diff
        have h_eq : A - (A - B) = B := by linarith
        have h_dvd_B : S ∣ B := by
          rw [← h_eq]
          exact dvd_sub hA_div hAB_diff
        simpa [hB] using h_dvd_B
      exact hLHS_div

  have h_main : (2 : ℤ)^(2*k+2) ∣ d 0 k ∧ ¬ (2 : ℤ)^(2*k+3) ∣ d 0 k := by
    have h := hd_mod k hk 0
    rcases h with ⟨t, ht⟩
    have h_div : (2 : ℤ)^(2*k+2) ∣ d 0 k := by
      rw [sub_eq_iff_eq_add'] at ht
      rw [ht]
      use 1 + 2*t
      ring
    have h_not_div : ¬ (2 : ℤ)^(2*k+3) ∣ d 0 k := by
      intro h_dvd
      have h_dvd' : (2 : ℤ)^(2*k+3) ∣ (2 : ℤ)^(2*k+2) := by
        have : (2 : ℤ)^(2*k+2) = d 0 k - (2 : ℤ)^(2*k+3) * t := by linarith
        rw [this]
        exact dvd_sub h_dvd (dvd_mul_of_dvd_left (dvd_refl ((2 : ℤ)^(2*k+3))) t)
      have h_lt : (2 : ℤ)^(2*k+2) < (2 : ℤ)^(2*k+3) := by
        have h : (2*k+2 : ℕ) < 2*k+3 := by omega
        have hpos : 1 < (2 : ℕ) := by norm_num
        have h_nat := Nat.pow_lt_pow_right hpos h
        exact_mod_cast h_nat
      have h_pos1 : 0 < (2 : ℤ)^(2*k+2) := by positivity
      have h_pos2 : 0 < (2 : ℤ)^(2*k+3) := by positivity
      rcases h_dvd' with ⟨c, hc⟩

      by_cases hc_nonpos : c ≤ 0
      ·
        have h_nonpos : (2 : ℤ)^(2*k+3) * c ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hc_nonpos
        linarith
      ·
        have hc_ge1 : 1 ≤ c := by omega
        have h_ineq : (2 : ℤ)^(2*k+2) ≥ (2 : ℤ)^(2*k+3) := by
          rw [hc]
          nlinarith [pow_pos (by norm_num : 0 < (2 : ℤ)) (2*k+3)]
        linarith
    exact ⟨h_div, h_not_div⟩

  have h_d0_eq : d 0 k = b (2 ^ (k+1)) - 2 * b (2 ^ k) := by
    dsimp [d]
    simp [b]
  rw [h_d0_eq] at h_main
  exact h_main