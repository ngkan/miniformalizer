import Mathlib

open Real
open Set
open scoped BigOperators

set_option maxHeartbeats 0

noncomputable abbrev putnam_2025_b6_solution : ℝ := 1/4

theorem putnam_2025_b6 :
    IsGreatest
      {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
        ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}
      putnam_2025_b6_solution := by
  constructor
  ·
    let g : ℕ → ℕ := fun n => n * n
    have hgpos : ∀ n : ℕ, 0 < n → 0 < g n := by
      intro n hn
      have : 0 < n * n := mul_pos hn hn
      simpa [g] using this
    have hgineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ (1/4 : ℝ)) ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
      intro n hn
      have hnℝ : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
      calc
        ((g (g n) : ℝ) ^ (1/4 : ℝ)) = (((n:ℝ)^2)^2) ^ (1/4 : ℝ) := by
          simp [g, pow_two]
        _ = ((n:ℝ)^(4 : ℕ)) ^ (1/4 : ℝ) := by ring
        _ = ((n:ℝ)^(4 : ℝ)) ^ (1/4 : ℝ) := by norm_cast
        _ = (n:ℝ) ^ ((4 : ℝ) * (1/4 : ℝ)) := by
          rw [Real.rpow_mul hnℝ]
        _ = (n:ℝ) ^ (1 : ℝ) := by ring
        _ = (n:ℝ) := by rw [Real.rpow_one]
        _ ≤ 2 * (n:ℝ) + 1 := by nlinarith
        _ = ((n:ℝ) + 1)^2 - (n:ℝ)^2 := by ring
        _ = ((g (n + 1) : ℕ) : ℝ) - (g n : ℝ) := by
          simpa [g, pow_two]
    exact ⟨g, hgpos, hgineq⟩
  ·
    intro r hr
    rcases hr with ⟨g, hgpos, hgineq⟩
    by_contra h

    have hr_gt_quarter : r > 1/4 := lt_of_not_ge h
    have hrpos : 0 < r := by linarith

    have hg_ge_one : ∀ n : ℕ, 0 < n → 1 ≤ g n := by
      intro n hn
      have := hgpos n hn
      omega
    have h_diff_ge_one_nat : ∀ n : ℕ, 0 < n → g n + 1 ≤ g (n+1) := by
      intro n hn
      have hggn_ge_one_real : (1 : ℝ) ≤ (g (g n) : ℝ) := by
        exact_mod_cast hg_ge_one (g n) (hgpos n hn)
      have hpow : (1 : ℝ) ≤ ((g (g n) : ℝ) ^ r) := by
        calc
          (1 : ℝ) = (1 : ℝ) ^ r := by simp
          _ ≤ ((g (g n) : ℝ) ^ r) := Real.rpow_le_rpow (by norm_num) hggn_ge_one_real hrpos.le
      have hdiff_real : (g n : ℝ) + 1 ≤ (g (n+1) : ℝ) := by linarith [hgineq n hn]
      exact_mod_cast hdiff_real
    have hg_ge_n : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ (g n : ℝ) := by
      intro n hn
      induction' n with k ih
      · exfalso; exact lt_irrefl _ hn
      · rw [show (k.succ : ℝ) = (k : ℝ) + 1 by simp]
        by_cases hk : 0 < k
        · have h_diff := h_diff_ge_one_nat k hk
          have h_diff_real : (g k : ℝ) + 1 ≤ (g (k.succ : ℕ) : ℝ) := by exact_mod_cast h_diff
          have ih_real : (k : ℝ) ≤ (g k : ℝ) := ih hk
          linarith
        · have hk0 : k = 0 := by omega
          subst hk0
          exact_mod_cast hg_ge_one 1 (by norm_num)

    set ε := r - 1/4 with hε_def
    have hε_pos : 0 < ε := by linarith

    let b : ℕ → ℝ := λ n => Nat.recOn n (1 : ℝ) (fun _ bk => r * bk ^ 2 + 1)
    have hb0 : b 0 = 1 := rfl
    have hb_succ : ∀ k : ℕ, b (k+1) = r * (b k) ^ 2 + 1 := by
      intro k
      calc
        b (k+1) = (λ n => Nat.recOn n (1 : ℝ) (fun _ bk => r * bk ^ 2 + 1)) (k+1) := rfl
        _ = Nat.recOn (k+1) (1 : ℝ) (fun _ bk => r * bk ^ 2 + 1) := rfl
        _ = (fun _ bk => r * bk ^ 2 + 1) k (Nat.recOn k (1 : ℝ) (fun _ bk => r * bk ^ 2 + 1)) := rfl
        _ = r * (Nat.recOn k (1 : ℝ) (fun _ bk => r * bk ^ 2 + 1)) ^ 2 + 1 := rfl
        _ = r * (b k) ^ 2 + 1 := rfl

    have diff_pow_le (p : ℝ) (hp : 0 ≤ p) (N : ℕ) : ((N : ℝ) + 1) ^ (p + 1) - (N : ℝ) ^ (p + 1) ≤ (p + 1) * (((N : ℝ) + 1) ^ p) := by
      have hp1 : 1 ≤ p + 1 := by linarith
      have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
      have hconvex : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => x ^ (p + 1)) :=
        convexOn_rpow hp1
      have hx : (N : ℝ) ∈ Ici (0 : ℝ) := hN
      have hy : (N : ℝ) + 1 ∈ Ici (0 : ℝ) := by
        apply Set.mem_Ici.mpr
        nlinarith
      have hxy : (N : ℝ) < (N : ℝ) + 1 := by nlinarith
      have hderiv : HasDerivAt (fun x : ℝ => x ^ (p + 1)) ((p + 1) * (((N : ℝ) + 1) ^ p)) ((N : ℝ) + 1) := by
        have := hasDerivAt_rpow_const (Or.inr hp1) (x := (N : ℝ) + 1)
        simpa [add_sub_cancel] using this
      have hdiff' : DifferentiableAt ℝ (fun x : ℝ => x ^ (p + 1)) ((N : ℝ) + 1) :=
        hderiv.differentiableAt
      have h_slope := hconvex.slope_le_deriv hx hy hxy hdiff'
      have hderiv_eq : deriv (fun x : ℝ => x ^ (p + 1)) ((N : ℝ) + 1) = (p + 1) * (((N : ℝ) + 1) ^ p) :=
        hderiv.deriv
      have hslope_eq : slope (fun x : ℝ => x ^ (p + 1)) (N : ℝ) ((N : ℝ) + 1) = (((N : ℝ) + 1) ^ (p + 1) - (N : ℝ) ^ (p + 1)) := by
        unfold slope
        have hdenom : ((N : ℝ) + 1 - (N : ℝ)) = 1 := by ring
        rw [hdenom, inv_one, one_smul]
        simp
      rw [hslope_eq, hderiv_eq] at h_slope
      exact h_slope

    have rpow_le_rpow_two_mul (p : ℝ) (hp : 0 ≤ p) (N : ℕ) (hN : 1 ≤ N) : ((N : ℝ) + 1) ^ p ≤ (2 ^ p) * ((N : ℝ) ^ p) := by
      have hineq : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have h_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
      calc
        ((N : ℝ) + 1) ^ p ≤ (2 * (N : ℝ)) ^ p := Real.rpow_le_rpow (by nlinarith) hineq hp
        _ = (2 ^ p) * ((N : ℝ) ^ p) := by rw [Real.mul_rpow (by norm_num) h_nonneg]

    have hstep (b_val C : ℝ) (hCpos : 0 < C) (hb_nonneg : 0 ≤ b_val)
        (h_ge : ∀ n : ℕ, 1 ≤ n → (g n : ℝ) ≥ C * (n : ℝ) ^ b_val) :
        ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n → (g n : ℝ) ≥ C' * (n : ℝ) ^ (r * b_val ^ 2 + 1) := by
      set p := r * b_val ^ 2 with hp_def
      have hp_nonneg : 0 ≤ p := by
        nlinarith [sq_nonneg b_val, hrpos]
      set D := C ^ (r * (1 + b_val)) with hD_def
      have hDpos : 0 < D := Real.rpow_pos_of_pos hCpos _
      have h_diff : ∀ n : ℕ, 0 < n → (g (n+1) : ℝ) - (g n : ℝ) ≥ D * (n : ℝ) ^ p := by
        intro n hn
        have hn1 : 1 ≤ n := by omega
        have hgn_ge_one : 1 ≤ g n := by exact_mod_cast hg_ge_one n hn
        have h_ge_n : (g n : ℝ) ≥ C * (n : ℝ) ^ b_val := h_ge n hn1
        have h_ge_gn : (g (g n) : ℝ) ≥ C * ((g n : ℝ) ^ b_val) := by
          apply h_ge (g n)
          exact_mod_cast hgn_ge_one
        have hineq' := hgineq n hn
        have h_ggn_pow_r : ((g (g n) : ℝ) ^ r) ≥ D * (n : ℝ) ^ p := by
          calc
            ((g (g n) : ℝ) ^ r) ≥ (C * ((g n : ℝ) ^ b_val)) ^ r :=
              Real.rpow_le_rpow (by positivity) h_ge_gn hrpos.le
            _ = (C ^ r) * (((g n : ℝ) ^ b_val) ^ r) := by rw [Real.mul_rpow (by positivity) (by positivity)]
            _ = (C ^ r) * ((g n : ℝ) ^ (b_val * r)) := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ (g n : ℝ)) b_val r]
            _ ≥ (C ^ r) * ((C * (n : ℝ) ^ b_val) ^ (b_val * r)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow (by positivity) h_ge_n (by nlinarith)
            _ = (C ^ r) * ((C ^ (b_val * r)) * (((n : ℝ) ^ b_val) ^ (b_val * r))) := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
            _ = (C ^ r) * ((C ^ (b_val * r)) * ((n : ℝ) ^ (b_val * (b_val * r)))) := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)) b_val (b_val * r)]
            _ = (C ^ r * C ^ (b_val * r)) * ((n : ℝ) ^ (r * b_val ^ 2)) := by ring
            _ = (C ^ (r + (b_val * r))) * ((n : ℝ) ^ (r * b_val ^ 2)) := by
              rw [Real.rpow_add (by positivity : 0 < C) r (b_val * r)]
            _ = (C ^ (r * (1 + b_val))) * ((n : ℝ) ^ (r * b_val ^ 2)) := by ring
            _ = D * (n : ℝ) ^ p := by rw [hD_def, hp_def]
        linarith
      set C1 := min ((g 1 : ℝ)) (D / ((p + 1) * (2 ^ p))) with hC1_def
      have hC1pos : 0 < C1 := by
        apply lt_min_iff.mpr
        constructor
        · have : 0 < g 1 := hgpos 1 (by norm_num)
          exact_mod_cast this
        · refine div_pos hDpos (by positivity)
      have h_ge_main : ∀ N : ℕ, 1 ≤ N → (g N : ℝ) ≥ C1 * (N : ℝ) ^ (p + 1) := by
        intro N hN
        induction' N with N ih
        · linarith
        · by_cases hN' : 1 ≤ N
          · have ih' := ih hN'
            have hNpos : 0 < N := by omega
            have h_diff_N := h_diff N hNpos
            have h_ineq : C1 * ((N : ℝ) ^ (p + 1)) + D * ((N : ℝ) ^ p) ≥ C1 * (((N : ℝ) + 1) ^ (p + 1)) := by
              have hNp_nonneg : 0 ≤ (N : ℝ) ^ p := by positivity
              have hbound : ((N : ℝ) + 1) ^ (p + 1) - (N : ℝ) ^ (p + 1) ≤ (p + 1) * (2 ^ p) * (N : ℝ) ^ p := by
                have h1 := diff_pow_le p hp_nonneg N
                have h2 : ((N : ℝ) + 1) ^ p ≤ (2 ^ p) * ((N : ℝ) ^ p) :=
                  rpow_le_rpow_two_mul p hp_nonneg N hN'
                nlinarith
              have hC1_le : C1 ≤ D / ((p + 1) * (2 ^ p)) := by
                rw [hC1_def]
                exact min_le_right _ _
              have h_mul : C1 * (((N : ℝ) + 1) ^ (p + 1) - (N : ℝ) ^ (p + 1)) ≤ C1 * ((p + 1) * (2 ^ p) * (N : ℝ) ^ p) := by
                nlinarith
              have h_mul2 : C1 * ((p + 1) * (2 ^ p) * (N : ℝ) ^ p) ≤ D * (N : ℝ) ^ p := by
                have h_pos : 0 < (p + 1) * (2 ^ p) := by positivity
                have hC1_mul : C1 * ((p + 1) * (2 ^ p)) ≤ D := by
                  exact (le_div_iff₀ h_pos).mp hC1_le
                nlinarith
              nlinarith
            have hg_next : (g (N+1 : ℕ) : ℝ) ≥ (g N : ℝ) + D * ((N : ℝ) ^ p) := by
              linarith
            have h_goal : (g (N+1 : ℕ) : ℝ) ≥ C1 * (((N : ℝ) + 1) ^ (p + 1)) := by
              linarith
            simpa using h_goal
          · have hN0 : N = 0 := by omega
            subst hN0
            simpa [hC1_def] using (by exact_mod_cast hg_ge_one 1 (by norm_num) : (1 : ℝ) ≤ (g 1 : ℝ))
      refine ⟨C1, hC1pos, h_ge_main⟩

    have h_main_ind : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (g n : ℝ) ≥ C * (n : ℝ) ^ (b k) := by
      intro k
      induction' k with k ih
      · refine ⟨1, by norm_num, λ n hn => ?_⟩
        simpa [hb0] using hg_ge_n n hn
      · rcases ih with ⟨C, hCpos, hC_ge⟩
        have hb_nonneg : 0 ≤ b k := by
          induction' k with k ih'
          · norm_num [b]
          · rw [hb_succ]
            nlinarith
        exact hstep (b k) C hCpos hb_nonneg hC_ge

    have hb_linear : ∀ k : ℕ, b k ≥ 1 + (k : ℝ) * ε := by
      intro k
      induction' k with k ih
      · norm_num [b]
      · have hb_succ_ge : b (k+1) ≥ b k + ε := by
          rw [hb_succ]
          have hbk_nonneg : 0 ≤ b k := by nlinarith [ih]
          have hbk_ge_one : 1 ≤ b k := by nlinarith [ih]
          have h_id : r * (b k) ^ 2 + 1 - b k = (r - 1/4) * (b k) ^ 2 + (((1/2 : ℝ) * (b k) - 1) ^ 2) := by
            ring
          have h_main : r * (b k) ^ 2 + 1 - b k ≥ ε := by
            rw [h_id]
            have h_term1 : (r - 1/4) * (b k) ^ 2 ≥ r - 1/4 := by
              have hsq_ge_one : 1 ≤ (b k) ^ 2 := by nlinarith
              nlinarith
            have h_term2 : 0 ≤ ((1/2 : ℝ) * (b k) - 1) ^ 2 := by positivity
            nlinarith
          nlinarith
        have htemp : b (k+1) ≥ 1 + ((k : ℝ) + 1) * ε := by
          linarith
        simpa [add_comm, add_left_comm, add_assoc] using htemp
    have h_exists_k : ∃ k : ℕ, r * b k > 1 := by
      have h_arch : ∃ k : ℕ, (k : ℝ) > (1/r - 1) / ε := by
        exact exists_nat_gt ((1/r - 1) / ε)
      rcases h_arch with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hbk : b k ≥ 1 + (k : ℝ) * ε := hb_linear k
      have htemp : 1/r - 1 < (k : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hk
      have hineq : 1 + (k : ℝ) * ε > 1/r := by nlinarith
      have hbk_gt_one_div_r : b k > 1/r := by linarith
      calc
        r * b k > r * (1/r) := mul_lt_mul_of_pos_left hbk_gt_one_div_r hrpos
        _ = 1 := by field_simp [hrpos.ne']
    rcases h_exists_k with ⟨k, hk⟩
    rcases h_main_ind k with ⟨C, hCpos, hC_ge⟩

    have h_exp : ∀ n : ℕ, 1 ≤ n → (g (n+1 : ℕ) : ℝ) ≥ (1 + C ^ r) * (g n : ℝ) := by
      intro n hn
      have hnpos : 0 < n := by omega
      have hineq' := hgineq n hnpos
      have hgn_ge_one : 1 ≤ g n := by exact_mod_cast hg_ge_one n hnpos
      have h_ge_n : (g n : ℝ) ≥ C * (n : ℝ) ^ (b k) := hC_ge n hn
      have h_ge_gn : (g (g n) : ℝ) ≥ C * ((g n : ℝ) ^ (b k)) := by
        apply hC_ge (g n)
        exact_mod_cast hgn_ge_one
      have h_ggn_pow_r : ((g (g n) : ℝ) ^ r) ≥ C ^ r * (g n : ℝ) := by
        calc
          ((g (g n) : ℝ) ^ r) ≥ (C * ((g n : ℝ) ^ (b k))) ^ r :=
            Real.rpow_le_rpow (by positivity) h_ge_gn hrpos.le
          _ = (C ^ r) * (((g n : ℝ) ^ (b k)) ^ r) := by rw [Real.mul_rpow (by positivity) (by positivity)]
          _ = (C ^ r) * ((g n : ℝ) ^ (b k * r)) := by
            rw [← Real.rpow_mul (by positivity : 0 ≤ (g n : ℝ)) (b k) r]
          _ ≥ (C ^ r) * (g n : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h_exp_ge_one : 1 ≤ b k * r := by linarith
            have hgn : 1 ≤ (g n : ℝ) := by exact_mod_cast hgn_ge_one
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgn h_exp_ge_one
      have h_diff : (g (n+1 : ℕ) : ℝ) - (g n : ℝ) ≥ C ^ r * (g n : ℝ) := by
        linarith
      nlinarith
    set L := 1 + C ^ r with hL_def
    have hL_gt_one : 1 < L := by
      rw [hL_def]
      have hC_pos' : 0 < C ^ r := Real.rpow_pos_of_pos hCpos _
      nlinarith

    have h_exp_growth : ∀ n : ℕ, 1 ≤ n → (g n : ℝ) ≥ (g 1 : ℝ) * L ^ (n - 1) := by
      apply Nat.le_induction
      · simp
      · intro m hm ih
        have h_exp_m := h_exp m hm
        have h_mul : L * ((g 1 : ℝ) * L ^ (m - 1)) = (g 1 : ℝ) * L ^ m := by
          calc
            L * ((g 1 : ℝ) * L ^ (m - 1)) = (g 1 : ℝ) * (L * L ^ (m - 1)) := by ring
            _ = (g 1 : ℝ) * L ^ ((m - 1) + 1) := by rw [pow_succ', mul_comm]
            _ = (g 1 : ℝ) * L ^ m := by rw [Nat.sub_add_cancel hm]
        calc
          (g (m+1 : ℕ) : ℝ) ≥ L * (g m : ℝ) := h_exp_m
          _ ≥ L * ((g 1 : ℝ) * L ^ (m - 1)) := by nlinarith
          _ = (g 1 : ℝ) * L ^ ((m+1 : ℕ) - 1) := by
            rw [show (m+1 : ℕ) - 1 = m by omega, h_mul]

    have hApos : 0 < (g 1 : ℝ) := by exact_mod_cast hgpos 1 (by norm_num)
    have h_exists_C' : ∃ C' : ℝ, 1 < C' ∧ C' < L := by
      refine ⟨(1 + L)/2, ?_, ?_⟩
      · linarith
      · linarith
    rcases h_exists_C' with ⟨C', hC'_gt_one, hC'_lt_L⟩
    have hC'_pos : 0 < C' := by linarith
    have h_logC'_pos : 0 < Real.log C' := Real.log_pos hC'_gt_one

    have h_ratio_gt_one : 1 < L / C' := (one_lt_div hC'_pos).mpr hC'_lt_L
    have h_pow_unbounded : ∃ M : ℕ, L / (g 1 : ℝ) < (L / C') ^ M :=
      pow_unbounded_of_one_lt (L / (g 1 : ℝ)) h_ratio_gt_one
    rcases h_pow_unbounded with ⟨M, hM⟩

    have h_eventually : ∀ m : ℕ, M ≤ m → 1 ≤ m → (g m : ℝ) ≥ (C' : ℝ) ^ m := by
      intro m hm hm1
      have h_lower := h_exp_growth m hm1

      have h_pow_mono : (L / C') ^ M ≤ (L / C') ^ m := by
        have h_base : 1 ≤ L / C' := by linarith
        exact pow_le_pow_right₀ h_base hm
      have h_ineq : L / (g 1 : ℝ) < (L / C') ^ m := by linarith

      have h_mul : (g 1 : ℝ) * L ^ (m - 1) ≥ (C' : ℝ) ^ m := by
        have hApos : 0 < (g 1 : ℝ) := hApos
        have hLpos : 0 < L := by
          rw [hL_def]
          have hCpos' : 0 < C ^ r := Real.rpow_pos_of_pos hCpos _
          linarith
        have hCpos' : 0 < C' := hC'_pos

        rw [div_pow] at h_ineq

        have h_ineq_cross : L * (C' : ℝ) ^ m < (g 1 : ℝ) * L ^ m := by
          have htemp := (div_lt_div_iff₀ hApos (pow_pos hCpos' m)).mp h_ineq

          simpa [mul_comm] using htemp

        have h_pow_eq : L ^ m = L * L ^ (m - 1) := by
          calc
            L ^ m = L ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm1]
            _ = L ^ (m - 1) * L := by rw [pow_succ]
            _ = L * L ^ (m - 1) := by ring
        have h_final : (C' : ℝ) ^ m < (g 1 : ℝ) * L ^ (m - 1) := by

          apply lt_of_mul_lt_mul_left ?_ (hLpos.le)
          calc
            L * (C' : ℝ) ^ m < (g 1 : ℝ) * L ^ m := h_ineq_cross
            _ = (g 1 : ℝ) * (L * L ^ (m - 1)) := by rw [h_pow_eq]
            _ = L * ((g 1 : ℝ) * L ^ (m - 1)) := by ring
        linarith
      linarith

    set threshold := (2 / (r^2 * Real.log C')) ^ 2 with h_threshold_def
    have h_threshold_pos : 0 < threshold := by positivity
    have h_exists_n : ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ (n : ℝ) + 2 ≤ (g n : ℝ) ∧ 2 / Real.sqrt (g (n+1)) < r^2 * Real.log C' := by

      have h_pow_eventually : ∀ᶠ (n : ℕ) in Filter.atTop, (n : ℝ) + 2 < (C' : ℝ) ^ n := by
        have hdiv : ∀ᶠ (n : ℕ) in Filter.atTop, ((n : ℝ) + 2) / (C' : ℝ) ^ n < 1 := by
          have h_tendsto1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (C' : ℝ) ^ n) Filter.atTop (nhds 0) := by
            simpa [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hC'_gt_one
          have h_tendsto_one_div : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (C' : ℝ) ^ n) Filter.atTop (nhds 0) := by
            simpa [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 hC'_gt_one
          have h_tendsto2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / (C' : ℝ) ^ n) Filter.atTop (nhds 0) := by
            have : (fun n : ℕ => (2 : ℝ) / (C' : ℝ) ^ n) = fun n => 2 * ((1 : ℝ) / (C' : ℝ) ^ n) := by
              ext n; ring
            rw [this]
            simpa [mul_zero] using h_tendsto_one_div.const_mul (2 : ℝ)
          have h_tendsto_sum : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (C' : ℝ) ^ n) Filter.atTop (nhds 0) := by
            have : (fun n : ℕ => ((n : ℝ) + 2) / (C' : ℝ) ^ n) = (fun n : ℕ => (n : ℝ) / (C' : ℝ) ^ n + (2 : ℝ) / (C' : ℝ) ^ n) := by
              ext n; push_cast; ring
            rw [this]
            simpa [add_zero] using h_tendsto1.add h_tendsto2
          have h := h_tendsto_sum.eventually_lt (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1)) (by norm_num : (0 : ℝ) < 1)
          simpa using h
        filter_upwards [hdiv] with n hn
        have hpos : 0 < (C' : ℝ) ^ n := pow_pos (by linarith) n
        exact (div_lt_one hpos).mp hn
      have h_pow_eventually2 : ∀ᶠ (n : ℕ) in Filter.atTop, threshold < (C' : ℝ) ^ n := by
        have h_tendsto_pow : Filter.Tendsto (fun n : ℕ => (C' : ℝ) ^ n) Filter.atTop Filter.atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hC'_gt_one
        exact h_tendsto_pow.eventually_gt_atTop threshold
      have h_both : ∀ᶠ (n : ℕ) in Filter.atTop, ((n : ℝ) + 2 < (C' : ℝ) ^ n) ∧ (threshold < (C' : ℝ) ^ n) := by
        filter_upwards [h_pow_eventually, h_pow_eventually2] with n hn1 hn2
        exact ⟨hn1, hn2⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_both
      let n := max M (max N 1)
      have hnN : N ≤ n := by
        calc N ≤ max N 1 := le_max_left _ _
        _ ≤ n := le_max_right _ _
      have hnM : M ≤ n := le_max_left _ _
      have hn_pos : 1 ≤ n := by
        calc 1 ≤ max N 1 := le_max_right _ _
        _ ≤ n := le_max_right _ _
      have hn_ineq : (n : ℝ) + 2 < (C' : ℝ) ^ n :=
        (hN n hnN).1
      have hn_threshold : threshold < (C' : ℝ) ^ n :=
        (hN n hnN).2
      have h_g_ge : (g n : ℝ) ≥ (C' : ℝ) ^ n := h_eventually n hnM hn_pos
      have h_sq_needed : 2 / Real.sqrt (g (n+1 : ℕ)) < r^2 * Real.log C' := by

        have hC'_pow_le : (C' : ℝ) ^ n ≤ (C' : ℝ) ^ (n+1 : ℕ) := by
          have h_base : 1 ≤ C' := by linarith
          refine pow_le_pow_right₀ h_base (by omega : n ≤ n+1)
        have h_gn1_ge : (g (n+1 : ℕ) : ℝ) ≥ (C' : ℝ) ^ (n+1 : ℕ) :=
          h_eventually (n+1) (by omega : M ≤ n+1) (by omega : 1 ≤ n+1)
        have h_gt : threshold < (g (n+1 : ℕ) : ℝ) := by
          linarith
        have h_sqrt_pos : 0 < Real.sqrt (g (n+1 : ℕ)) := Real.sqrt_pos.mpr (by
          have : 0 < g (n+1 : ℕ) := hgpos (n+1) (by omega)
          exact_mod_cast this)
        rw [h_threshold_def] at h_gt
        have h_sqrt_gt : 2 / (r^2 * Real.log C') < Real.sqrt (g (n+1 : ℕ)) := by

          have h_nonneg : 0 ≤ (g (n+1 : ℕ) : ℝ) := by positivity
          have h := Real.sqrt_lt_sqrt (by positivity : 0 ≤ (2 / (r^2 * Real.log C')) ^ 2) h_gt

          rw [Real.sqrt_sq (by positivity : 0 ≤ 2 / (r^2 * Real.log C'))] at h
          exact h

        have h_pos_log : 0 < r^2 * Real.log C' := by positivity
        have h_pos_sqrt : 0 < Real.sqrt (g (n+1 : ℕ)) := h_sqrt_pos
        have h_mul : 2 < (r^2 * Real.log C') * Real.sqrt (g (n+1 : ℕ)) := by
          calc
            2 = (2 / (r^2 * Real.log C')) * (r^2 * Real.log C') := by field_simp [h_pos_log.ne']
            _ < Real.sqrt (g (n+1 : ℕ)) * (r^2 * Real.log C') := by
              nlinarith
            _ = (r^2 * Real.log C') * Real.sqrt (g (n+1 : ℕ)) := by ring
        have h_result : 2 / Real.sqrt (g (n+1 : ℕ)) < r^2 * Real.log C' :=
          (div_lt_iff₀ h_pos_sqrt).mpr h_mul
        exact h_result
      have h_ineq_n : (n : ℝ) + 2 ≤ (g n : ℝ) := by
        have h_lt : (n : ℝ) + 2 < (C' : ℝ) ^ n := hn_ineq
        have h_ge : (g n : ℝ) ≥ (C' : ℝ) ^ n := h_g_ge
        linarith
      exact ⟨n, hnM, hn_pos, h_ineq_n, h_sq_needed⟩
    rcases h_exists_n with ⟨n, hnM, hn_pos, hn_ge_n2, hn_log⟩

    have hg_mono : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b → (g a : ℝ) ≤ (g b : ℝ) := by
      intro a b ha hb hle
      refine Nat.le_induction ?_ (fun k hk hik => ?_) b hle
      · rfl
      · have hkpos : 0 < k := Nat.lt_of_lt_of_le ha hk
        have h_diff := h_diff_ge_one_nat k hkpos
        have h_diff_real : (g k : ℝ) + 1 ≤ (g (k+1 : ℕ) : ℝ) := by exact_mod_cast h_diff
        linarith
    have h_chain1 : (g (n+2 : ℕ) : ℝ) ≤ ((g (n+1 : ℕ) : ℝ) ^ (1/r)) := by

      have h_gn_ge_n2 : (n : ℝ) + 2 ≤ (g n : ℝ) := hn_ge_n2
      have h_n2_le_gn : n+2 ≤ g n := by
        have h_real : (n : ℝ) + 2 ≤ (g n : ℝ) := h_gn_ge_n2
        exact_mod_cast h_real
      have h_mono : (g (n+2 : ℕ) : ℝ) ≤ (g (g n) : ℝ) := by
        have hpos_n2 : 0 < n+2 := by omega
        have hpos_gn : 0 < g n := by
          have h_real : (2 : ℝ) ≤ (g n : ℝ) := by linarith [hn_ge_n2]
          have : (0 : ℝ) < (g n : ℝ) := by linarith
          exact_mod_cast this
        exact hg_mono (n+2) (g n) hpos_n2 hpos_gn h_n2_le_gn

      have h_ggn_le : (g (g n) : ℝ) ≤ ((g (n+1 : ℕ) : ℝ) ^ (1/r)) := by
        have hineq' := hgineq n (by
          have : 0 < n := by omega
          exact this)
        have h_temp : ((g (g n) : ℝ) ^ r) ≤ (g (n+1 : ℕ) : ℝ) := by linarith
        calc
          (g (g n) : ℝ) = ((g (g n) : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]
          _ = ((g (g n) : ℝ) ^ (r * (1/r))) := by
            rw [show r * (1/r) = (1 : ℝ) by field_simp [hrpos.ne']]
          _ = (((g (g n) : ℝ) ^ r) ^ (1/r)) := by
            rw [Real.rpow_mul (by positivity : 0 ≤ (g (g n) : ℝ)) r (1/r)]
          _ ≤ ((g (n+1 : ℕ) : ℝ) ^ (1/r)) :=
            Real.rpow_le_rpow (by positivity) h_temp (by positivity)
      exact le_trans h_mono h_ggn_le
    have h_chain2 : (g (n+2 : ℕ) : ℝ) ≥ ((g (g (n+1 : ℕ)) : ℝ) ^ r) := by
      have hineq' := hgineq (n+1) (by omega : 0 < n+1)

      linarith
    have h_chain3 : (g (g (n+1 : ℕ)) : ℝ) ≥ (C' : ℝ) ^ ((g (n+1 : ℕ) : ℝ)) := by

      have h_gn1_ge_M : M ≤ g (n+1) := by
        have hn_ge_M : M ≤ n := hnM
        have h_gn1_ge_n : (n : ℝ) ≤ (g (n+1 : ℕ) : ℝ) := by
          have h := hg_ge_n (n+1) (by omega : 0 < n+1)

          have hn_le_n1 : (n : ℝ) ≤ (n+1 : ℝ) := by exact_mod_cast (by omega : n ≤ n+1)
          have h' : (n : ℝ) + 1 ≤ (g (n+1 : ℕ) : ℝ) := by simpa [Nat.cast_succ] using h
          exact le_trans hn_le_n1 h'
        have hn' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_M
        have h_real : (M : ℝ) ≤ (g (n+1 : ℕ) : ℝ) := by linarith
        exact_mod_cast h_real
      have hm : 1 ≤ g (n+1) := by exact_mod_cast hg_ge_one (n+1) (by omega)
      have h := h_eventually (g (n+1)) h_gn1_ge_M hm

      simpa [Real.rpow_natCast] using h

    have h_combined : (C' : ℝ) ^ (r * (g (n+1 : ℕ) : ℝ)) ≤ ((g (n+1 : ℕ) : ℝ) ^ (1/r)) := by
      calc
        (C' : ℝ) ^ (r * (g (n+1 : ℕ) : ℝ)) = (((C' : ℝ) ^ ((g (n+1 : ℕ) : ℝ))) ^ r) := by
          rw [← Real.rpow_mul (by positivity : 0 ≤ C') ((g (n+1 : ℕ) : ℝ)) r]
          ring
        _ ≤ ((g (g (n+1 : ℕ)) : ℝ) ^ r) := Real.rpow_le_rpow (by positivity) h_chain3 hrpos.le
        _ ≤ (g (n+2 : ℕ) : ℝ) := h_chain2
        _ ≤ ((g (n+1 : ℕ) : ℝ) ^ (1/r)) := h_chain1

    have h_log_ineq : r * (g (n+1 : ℕ) : ℝ) * Real.log C' ≤ (1/r) * Real.log ((g (n+1 : ℕ) : ℝ)) := by

      have hXpos : 0 < (g (n+1 : ℕ) : ℝ) := by
        exact_mod_cast hgpos (n+1) (by omega)
      have h := h_combined

      have hlog := Real.log_le_log (by positivity) h

      rw [Real.log_rpow (by positivity : 0 < C'), Real.log_rpow hXpos] at hlog

      linarith

    have h_log_bound : Real.log ((g (n+1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt ((g (n+1 : ℕ) : ℝ)) := by
      have h := Real.log_le_rpow_div (by positivity : 0 ≤ (g (n+1 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) < 1/2)

      have h_eq : ((g (n+1 : ℕ) : ℝ) ^ ((1/2 : ℝ))) / ((1/2 : ℝ)) = 2 * Real.sqrt ((g (n+1 : ℕ) : ℝ)) := by
        calc
          ((g (n+1 : ℕ) : ℝ) ^ ((1/2 : ℝ))) / ((1/2 : ℝ)) = ((g (n+1 : ℕ) : ℝ) ^ ((1/2 : ℝ))) * (2 : ℝ) := by ring
          _ = 2 * ((g (n+1 : ℕ) : ℝ) ^ ((1/2 : ℝ))) := by ring
          _ = 2 * Real.sqrt ((g (n+1 : ℕ) : ℝ)) := by rw [Real.sqrt_eq_rpow]
      rw [h_eq] at h
      exact h

    have h_final : r^2 * Real.log C' * (g (n+1 : ℕ) : ℝ) ≤ Real.log ((g (n+1 : ℕ) : ℝ)) := by
      set X := (g (n+1 : ℕ) : ℝ) with hX_def
      have h := h_log_ineq

      have h_mul : r * ((r * X) * Real.log C') ≤ r * ((1/r) * Real.log X) :=
        mul_le_mul_of_nonneg_left h (by linarith)

      have h_left : r * ((r * X) * Real.log C') = r^2 * Real.log C' * X := by ring
      have h_right : r * ((1/r) * Real.log X) = Real.log X := by
        field_simp [hrpos.ne']
      rw [h_left, h_right] at h_mul
      exact h_mul

    have h_contra : r^2 * Real.log C' * (g (n+1 : ℕ) : ℝ) > Real.log ((g (n+1 : ℕ) : ℝ)) := by
      have hX_nonneg : 0 ≤ (g (n+1 : ℕ) : ℝ) := by positivity
      have h_sqrtX_pos : 0 < Real.sqrt ((g (n+1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by
        exact_mod_cast hgpos (n+1) (by omega))
      have h_ineq1 : 2 < r^2 * Real.log C' * Real.sqrt ((g (n+1 : ℕ) : ℝ)) :=
        (div_lt_iff₀ h_sqrtX_pos).mp hn_log
      have h_ineq2 : 2 * Real.sqrt ((g (n+1 : ℕ) : ℝ)) < r^2 * Real.log C' * (g (n+1 : ℕ) : ℝ) := by
        calc
          2 * Real.sqrt ((g (n+1 : ℕ) : ℝ)) < (r^2 * Real.log C' * Real.sqrt ((g (n+1 : ℕ) : ℝ))) * Real.sqrt ((g (n+1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_right h_ineq1 h_sqrtX_pos
          _ = r^2 * Real.log C' * ((Real.sqrt ((g (n+1 : ℕ) : ℝ))) ^ 2) := by ring
          _ = r^2 * Real.log C' * (g (n+1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hX_nonneg]
      nlinarith
    nlinarith