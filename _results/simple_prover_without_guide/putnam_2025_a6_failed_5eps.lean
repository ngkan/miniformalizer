import Mathlib

def b : ℕ → ℤ
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by

  set a : ℕ → ℤ := λ n => 2 * b n + 1 with ha
  have ha0 : a 0 = 1 := by
    dsimp [a, b]
  have ha_succ : ∀ n : ℕ, a (n + 1) = (a n) ^ 2 - (a n) + 3 := by
    intro n; dsimp [a, b]; ring
  set f : ℤ → ℤ := λ x => x ^ 2 - x + 3 with hf
  have ha_succ_f : ∀ n : ℕ, a (n + 1) = f (a n) := by
    intro n; dsimp [f, a, b]; ring
  have f_diff : ∀ x y : ℤ, f x - f y = (x - y) * (x + y - 1) := by
    intro x y
    have h1 : f x = x^2 - x + 3 := rfl
    have h2 : f y = y^2 - y + 3 := rfl
    rw [h1, h2]
    ring

  have f_iter_diff : ∀ (m : ℕ) (x y : ℤ),
      f^[m] x - f^[m] y = (x - y) * (∏ i ∈ Finset.range m, (f^[i] x + f^[i] y - 1)) := by
    intro m
    induction m with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rw [ih (f x) (f y)]
      rw [f_diff x y]
      have hprod : (∏ i ∈ Finset.range m, (f^[i] (f x) + f^[i] (f y) - 1)) =
                   (∏ i ∈ Finset.range m, (f^[i+1] x + f^[i+1] y - 1)) := by
        refine Finset.prod_congr rfl (λ i hi => ?_)
        rw [← Function.iterate_succ_apply f i x, ← Function.iterate_succ_apply f i y]
      rw [hprod]
      rw [Finset.prod_range_succ' (λ i => (f^[i] x + f^[i] y - 1)) m]
      simp [Function.iterate_zero]
      ring

  have a_eq_iter : ∀ n : ℕ, a n = f^[n] (a 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [ha_succ_f, ih, Function.iterate_succ_apply']

  let S : ℕ → ℕ → ℤ := λ n i =>
    Nat.rec (1 : ℤ) (λ j ih => ih * (a (n + j) + a j - 1)) i
  let Q : ℕ → ℤ := λ n => S n n
  have S_succ : ∀ n i : ℕ, S n (i+1) = S n i * (a (n + i) + a i - 1) := by
    intro n i
    simp [S]
  have S_zero : ∀ n : ℕ, S n 0 = 1 := λ n => rfl

  have diff_a_S : ∀ n i : ℕ, a (n + i) - a i = (a n - 1) * S n i := by
    intro n i
    induction i with
    | zero => simp [S_zero, ha0]
    | succ i ih =>
      rw [show a (n + (i+1)) = f (a (n + i)) from ha_succ_f (n + i),
          show a (i+1) = f (a i) from ha_succ_f i]
      rw [f_diff, ih]
      rw [S_succ n i]
      ring

  have S_eq_prod : ∀ n i : ℕ, S n i = ∏ j ∈ Finset.range i, (a (n + j) + a j - 1) := by
    intro n i
    induction i with
    | zero => simp [S]
    | succ i ih =>
      rw [S_succ n i, ih, Finset.prod_range_succ]

  have ha_iter : ∀ n i : ℕ, f^[i] (a n) = a (n + i) := by
    intro n i
    rw [a_eq_iter n, a_eq_iter (n + i), ← Function.iterate_add_apply f i n (a 0), Nat.add_comm]

  have ha_2n_minus_an : ∀ n : ℕ, a (2*n) - a n = (a n - 1) * Q n := by
    intro n
    have h2n : (2*n : ℕ) = n + n := by omega
    rw [h2n, ← ha_iter n n]
    have hleft : f^[n] (a n) - a n = f^[n] (a n) - f^[n] (a 0) := by
      rw [a_eq_iter n]
    rw [hleft, f_iter_diff n (a n) (a 0)]
    have hprod_eq : (∏ i ∈ Finset.range n, (f^[i] (a n) + f^[i] (a 0) - 1)) = Q n := by
      dsimp [Q]
      rw [S_eq_prod n n]
      refine Finset.prod_congr rfl (λ i hi => ?_)
      rw [ha_iter n i, ha_iter 0 i, zero_add]
    rw [hprod_eq, ha0]

  have h_main_rel : ∀ n : ℕ, b (2*n) - 2 * b n = b n * (Q n - 1) := by
    intro n
    have h1 : a (2*n) - a n = (a n - 1) * Q n := ha_2n_minus_an n
    have h2 : a n - 1 = 2 * b n := by dsimp [a]; ring
    have h3 : a (2*n) - 2 * a n + 1 = 2 * (b (2*n) - 2 * b n) := by dsimp [a]; ring
    have h4 : a (2*n) - 2 * a n + 1 = 2 * b n * (Q n - 1) := by
      calc
        a (2*n) - 2 * a n + 1 = (a (2*n) - a n) - (a n - 1) := by ring
        _ = ((a n - 1) * Q n) - (a n - 1) := by rw [h1]
        _ = (a n - 1) * (Q n - 1) := by ring
        _ = (2 * b n) * (Q n - 1) := by rw [h2]
        _ = 2 * b n * (Q n - 1) := by ring
    linarith

  have hS_diff : ∀ n i : ℕ, S n (i+1) - S n i = 2 * (b (n + i) + b i) * S n i := by
    intro n i
    rw [S_succ n i]
    have hsum : a (n + i) + a i - 2 = 2 * (b (n + i) + b i) := by dsimp [a]; ring
    calc
      S n i * (a (n + i) + a i - 1) - S n i = S n i * (a (n + i) + a i - 2) := by ring
      _ = S n i * (2 * (b (n + i) + b i)) := by rw [hsum]
      _ = 2 * (b (n + i) + b i) * S n i := by ring

  have telescop_generic : ∀ (g : ℕ → ℤ) (n : ℕ), g n - g 0 = (∑ i ∈ Finset.range n, (g (i+1) - g i)) := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      omega

  have hQ_telescope : ∀ n : ℕ, Q n - 1 = 2 * (∑ i ∈ Finset.range n, ((b (n + i) + b i) * S n i)) := by
    intro n
    have ht := telescop_generic (S n) n
    have ht' : Q n - 1 = (∑ i ∈ Finset.range n, (S n (i+1) - S n i)) := by
      dsimp [Q]
      simpa [S_zero n] using ht
    rw [ht']
    rw [Finset.sum_congr rfl (λ i hi => by rw [hS_diff n i])]
    simp [Finset.mul_sum, mul_assoc]

  have diff_b_S : ∀ n i : ℕ, b (n + i) - b i = b n * S n i := by
    intro n i
    have h := diff_a_S n i
    dsimp [a] at h
    linarith

  have hS_odd : ∀ n i : ℕ, Odd (S n i) := by
    intro n i
    induction i with
    | zero => rw [S_zero n]; exact ⟨0, by ring⟩
    | succ i ih =>
      rw [S_succ n i]
      have h_odd : Odd (a (n + i) + a i - 1) := by
        dsimp [a]
        refine ⟨b (n + i) + b i, ?_⟩
        ring
      rcases ih with ⟨k, hk⟩
      rcases h_odd with ⟨l, hl⟩
      refine ⟨k * (2*l + 1) + l, ?_⟩
      rw [hk, hl]
      ring

  have prod_diff_range (L : ℕ) (f g : ℕ → ℤ) :
      (∏ i ∈ Finset.range L, f i) - (∏ i ∈ Finset.range L, g i) =
      ∑ k ∈ Finset.range L, ((f k - g k) * (∏ i ∈ Finset.range k, f i) * (∏ i ∈ Finset.range (L - k - 1), g (k + i + 1))) := by
    induction L with
    | zero => simp
    | succ L ih =>
      have h_range_succ : Finset.range (L+1) = insert L (Finset.range L) := by
        simp [Finset.range]
      rw [h_range_succ, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      set F := ∏ i ∈ Finset.range L, f i with hF
      set G := ∏ i ∈ Finset.range L, g i with hG
      rw [Finset.sum_insert (by simp)]
      have h_term_L : ((f L - g L) * (∏ i ∈ Finset.range L, f i) * (∏ i ∈ Finset.range ((L+1) - L - 1), g (L + i + 1))) =
          (f L - g L) * F := by
        have : (L+1 : ℕ) - L - 1 = 0 := by omega
        rw [this, Finset.range_zero, Finset.prod_empty, mul_one]
      rw [h_term_L]
      have h_prod_succ : ∀ k, k < L → (∏ i ∈ Finset.range ((L+1) - k - 1), g (k + i + 1)) =
          (∏ i ∈ Finset.range (L - k - 1), g (k + i + 1)) * g L := by
        intro k hk
        have h_eq : (L+1 : ℕ) - k - 1 = L - k := by omega
        rw [h_eq]
        have hpos : L - k = ((L - k - 1) + 1) := by omega
        rw [hpos]
        rw [Finset.prod_range_succ]
        have h_last : k + (L - k - 1) + 1 = L := by omega
        rw [h_last]
        have h_simp : (L - k - 1 : ℕ) + 1 - 1 = L - k - 1 := by omega
        rw [h_simp]
      have h_sum_eq : (∑ k ∈ Finset.range L, ((f k - g k) * (∏ i ∈ Finset.range k, f i) * (∏ i ∈ Finset.range ((L+1) - k - 1), g (k + i + 1)))) =
          g L * (∑ k ∈ Finset.range L, ((f k - g k) * (∏ i ∈ Finset.range k, f i) * (∏ i ∈ Finset.range (L - k - 1), g (k + i + 1)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (λ k hk => ?_)
        have hkL : k < L := Finset.mem_range.1 hk
        rw [h_prod_succ k hkL]
        ring
      rw [h_sum_eq]
      have h_sum_eq2 : (∑ k ∈ Finset.range L, ((f k - g k) * (∏ i ∈ Finset.range k, f i) * (∏ i ∈ Finset.range (L - k - 1), g (k + i + 1)))) = F - G := by
        rw [← ih]
      rw [h_sum_eq2]
      ring

  have h_induction : ∀ k : ℕ, 1 ≤ k → (
      (∃ u, b (2 ^ k) = (2 : ℤ)^(k+1) * u ∧ Odd u) ∧
      (∃ w, Q (2 ^ k) - 1 = (2 : ℤ)^(k+1) * w ∧ Odd w)) := by
    intro k hk
    refine Nat.le_induction ?_ (λ m hm h_ih => ?_) k hk
    ·
      refine ⟨?_, ?_⟩
      ·
        refine ⟨1, ?_, ?_⟩
        · norm_num [b]
        · exact ⟨0, by ring⟩
      ·
        have hQ2 : Q 2 - 1 = 692 := by
          dsimp [Q]
          have hS1 : S 2 1 = 9 := by
            rw [show (1:ℕ) = 0+1 by omega, S_succ 2 0, S_zero 2]
            norm_num [a, b]
          have hS2 : S 2 2 = 693 := by
            rw [show (2:ℕ) = 1+1 by omega, S_succ 2 1, hS1]
            norm_num [a, b]
          rw [hS2]; norm_num
        refine ⟨173, ?_, ?_⟩
        · have h_pow1 : (2:ℕ)^1 = 2 := by norm_num
          rw [h_pow1]
          rw [hQ2]
          norm_num
        · refine ⟨86, ?_⟩; ring
    ·
      rcases h_ih with ⟨hA, hC⟩
      rcases hA with ⟨u, hu, hu_odd⟩
      rcases hC with ⟨w, hw, hw_odd⟩

      set n := 2 ^ m with hn
      have hn_pos : n > 0 := by
        apply pow_pos (by norm_num) m
      have hn_even : 2 ∣ (n : ℤ) := by
        rw [hn]
        have : 1 ≤ m := hm

        have h_pow : (2 : ℤ)^1 ∣ (2 : ℤ)^m := pow_dvd_pow 2 hm
        simpa using h_pow

      have hb2n : b (2*n) = b n * (Q n + 1) := by
        have h := h_main_rel n
        linarith
      have hA_next : ∃ u', b (2*n) = (2 : ℤ)^(m+1+1) * u' ∧ Odd u' := by
        rw [hb2n, hu]

        set u' := u * (1 + (2 : ℤ)^m * w) with hu'_def
        have h_odd_one_plus : Odd (1 + (2 : ℤ)^m * w) := by
          have h_pow_eq : (2 : ℤ)^m = 2 * (2 : ℤ)^(m-1) := by
            calc
              (2 : ℤ)^m = (2 : ℤ)^((m-1)+1) := by rw [Nat.sub_add_cancel hm]
              _ = (2 : ℤ)^(m-1) * 2 := by rw [pow_succ]
              _ = 2 * (2 : ℤ)^(m-1) := by ring
          refine ⟨(2 : ℤ)^(m-1) * w, ?_⟩
          rw [h_pow_eq]; ring
        have hu'_odd : Odd u' := by
          rw [hu'_def]
          exact Odd.mul hu_odd h_odd_one_plus
        have hQplus : Q n + 1 = (2 : ℤ)^(m+1) * w + 2 := by
          linarith [hw]
        refine ⟨u', ?_, hu'_odd⟩
        calc
          ((2 : ℤ)^(m+1) * u) * (Q n + 1) = ((2 : ℤ)^(m+1) * u) * ((2 : ℤ)^(m+1) * w + 2) := by rw [hQplus]
          _ = ((2 : ℤ)^(m+1) * u) * (2 * (1 + (2 : ℤ)^m * w)) := by ring
          _ = (2 : ℤ)^(m+2) * (u * (1 + (2 : ℤ)^m * w)) := by ring
          _ = (2 : ℤ)^(m+2) * u' := by rw [hu'_def]

      have hC_next : ∃ w', Q (2*n) - 1 = (2 : ℤ)^((m+1)+1) * w' ∧ Odd w' := by

        have hQ_prod (n' : ℕ) : Q n' = ∏ i ∈ Finset.range n', (a (n' + i) + a i - 1) := by
          dsimp [Q]
          rw [S_eq_prod n' n']
        set M := (2 : ℤ)^(m+2) with hM
        set M₂ := (2 : ℤ)^(m+3) with hM₂
        have hM₂_eq : M₂ = 2 * M := by
          rw [hM₂, hM]; ring
        have hM_ne : M ≠ 0 := by
          rw [hM]; apply pow_ne_zero; norm_num
        have h_odd_a : ∀ i, Odd (a i) := by
          intro i; dsimp [a]; refine ⟨b i, ?_⟩; ring
        have h_odd_g : ∀ i, Odd (a (n + i) + a i - 1) := by
          intro i; rcases h_odd_a (n+i) with ⟨k, hk⟩; rcases h_odd_a i with ⟨l, hl⟩
          refine ⟨k + l, ?_⟩; rw [hk, hl]; ring
        have ha_n_minus_one : a n - 1 = M * u := by
          dsimp [a]; rw [hu, hM]; ring
        have h_odd_u : Odd u := hu_odd
        rcases hA_next with ⟨u', hu', hu'_odd⟩

        have h_diff_factor : ∀ i, ∃ d : ℤ, a (2*n + i) - a (n + i) = M * d ∧ Odd d := by
          intro i
          have htemp := diff_a_S n (n + i)
          rw [show (n : ℕ) + (n + i) = 2*n + i by omega] at htemp
          rw [ha_n_minus_one] at htemp
          set d := u * S n (n + i) with hd
          have h_eq : a (2*n + i) - a (n + i) = M * d := by
            rw [hd]
            rw [htemp]; ring
          have h_odd : Odd d := by
            rw [hd]
            have h_odd_S : Odd (S n (n + i)) := hS_odd n (n + i)
            rcases hu_odd with ⟨a, ha⟩
            rcases h_odd_S with ⟨b, hb⟩
            refine ⟨a*(2*b+1) + b, ?_⟩
            rw [ha, hb]; ring
          exact ⟨d, h_eq, h_odd⟩
        choose d hd_eq hd_odd using h_diff_factor
        set f' := λ i => a (2*n + i) + a i - 1 with hf'
        set g' := λ i => a (n + i) + a i - 1 with hg'
        have h_fg_diff : ∀ i, f' i - g' i = M * d i := by
          intro i; dsimp [f', g']
          rw [show a (2*n + i) + a i - 1 - (a (n + i) + a i - 1) = a (2*n + i) - a (n + i) by ring]
          rw [hd_eq i]
        have h_odd_f' : ∀ i, Odd (f' i) := by
          intro i; dsimp [f']; rcases h_odd_a (2*n+i) with ⟨k, hk⟩; rcases h_odd_a i with ⟨l, hl⟩
          refine ⟨k + l, ?_⟩; rw [hk, hl]; ring
        have h_odd_g' : ∀ i, Odd (g' i) := h_odd_g

        have h_odd_prod : ∀ (t : Finset ℕ) (h : ℕ → ℤ), (∀ i ∈ t, Odd (h i)) → Odd (∏ i ∈ t, h i) := by
          intro t h h_odd
          refine Finset.prod_induction h (λ x => Odd x) ?_ ?_ (λ i hi => h_odd i hi)
          · intro x y hx hy
            rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
            refine ⟨a*(2*b+1)+b, ?_⟩; rw [ha, hb]; ring
          · exact ⟨0, by ring⟩
        set s := Finset.range (2*n) with hs
        have hs_even : 2 ∣ s.card := by
          rw [hs, Finset.card_range]; use n

        have h_diff_prod : M₂ ∣ (∏ i ∈ s, f' i) - (∏ i ∈ s, g' i) := by
          rw [prod_diff_range (2*n) f' g']

          have h_sum_eq : (∑ k ∈ s, ((f' k - g' k) * (∏ i ∈ Finset.range k, f' i) * (∏ i ∈ Finset.range (2*n - k - 1), g' (k + i + 1)))) =
                         (∑ k ∈ s, (M * (d k * (∏ i ∈ Finset.range k, f' i) * (∏ i ∈ Finset.range (2*n - k - 1), g' (k + i + 1))))) := by
            refine Finset.sum_congr rfl (λ k hk => ?_)
            rw [h_fg_diff k]
            ring
          rw [h_sum_eq]
          rw [← Finset.mul_sum]

          have h_sum_odd_even_card (t : Finset ℕ) (h : ℕ → ℤ) (h_odd : ∀ i ∈ t, Odd (h i)) (h_even : 2 ∣ (t.card : ℤ)) : 2 ∣ ∑ i ∈ t, h i := by
            have sum_mod_two (s' : Finset ℕ) (f' : ℕ → ℤ) : (∑ i ∈ s', f' i) % 2 = (∑ i ∈ s', (f' i % 2)) % 2 := by
              refine Finset.induction_on s' ?_ ?_
              · simp
              · intro a s' ha ih
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod, ih]
                omega
            have hmod : (∑ i ∈ t, h i) % 2 = 0 := by
              rw [sum_mod_two t h]
              have h_each_mod2 : ∀ i ∈ t, h i % 2 = 1 := by
                intro i hi
                rcases h_odd i hi with ⟨m, hm⟩
                rw [hm]
                omega
              rw [Finset.sum_congr rfl (λ i hi => by rw [h_each_mod2 i hi])]
              simp
              exact h_even
            exact Int.dvd_of_emod_eq_zero hmod
          have h_sum_even : 2 ∣ (∑ k ∈ s, (d k * (∏ i ∈ Finset.range k, f' i) * (∏ i ∈ Finset.range (2*n - k - 1), g' (k + i + 1)))) := by
            have h_odd_term : ∀ k ∈ s, Odd (d k * (∏ i ∈ Finset.range k, f' i) * (∏ i ∈ Finset.range (2*n - k - 1), g' (k + i + 1))) := by
              intro k hk
              have h_odd_dk : Odd (d k) := hd_odd k
              have h_odd_prod1 : Odd (∏ i ∈ Finset.range k, f' i) := h_odd_prod (Finset.range k) f' (λ i hi => h_odd_f' i)
              have h_odd_prod2 : Odd (∏ i ∈ Finset.range (2*n - k - 1), g' (k + i + 1)) :=
                h_odd_prod (Finset.range (2*n - k - 1)) (λ i => g' (k + i + 1)) (λ i hi => h_odd_g' (k + i + 1))

              rcases h_odd_dk with ⟨a, ha⟩; rcases h_odd_prod1 with ⟨b, hb⟩; rcases h_odd_prod2 with ⟨c, hc⟩
              refine ⟨a*(2*b+1)*(2*c+1) + b*(2*c+1) + c, ?_⟩
              rw [ha, hb, hc]; ring
            exact h_sum_odd_even_card s (λ k => d k * (∏ i ∈ Finset.range k, f' i) * (∏ i ∈ Finset.range (2*n - k - 1), g' (k + i + 1))) h_odd_term (by exact_mod_cast hs_even)
          rcases h_sum_even with ⟨L, hL⟩
          rw [hL]

          rw [hM₂_eq]
          exact ⟨L, by ring⟩

        have h_diff_prod2 : M₂ ∣ (∏ i ∈ s, g' i) - (Q n)^2 := by

          have h_split : (∏ i ∈ s, g' i) = (∏ i ∈ Finset.range n, g' i) * (∏ i ∈ Finset.range n, g' (n + i)) := by
            rw [hs, show (2*n : ℕ) = n + n by omega]
            rw [Finset.prod_range_add]
          rw [h_split]
          have hQ_eq : (∏ i ∈ Finset.range n, g' i) = Q n := by
            rw [hQ_prod n]
          rw [hQ_eq]
          set P := ∏ i ∈ Finset.range n, g' (n + i) with hP

          rw [sq]
          rw [← mul_sub]
          have hP_mod : M₂ ∣ P - Q n := by
            rw [← hQ_eq]
            dsimp [P]

            rw [prod_diff_range n (λ i => g' (n + i)) (λ i => g' i)]
            refine Finset.dvd_sum (λ k hk => ?_)

            have h_diff : M₂ ∣ g' (n + k) - g' k := by
              dsimp [g']
              rw [show a (n + (n + k)) + a (n + k) - 1 - (a (n + k) + a k - 1) = a (2*n + k) - a k by ring]
              rw [diff_a_S (2*n) k]

              rw [show a (2*n) - 1 = M₂ * u' by
                dsimp [a]; rw [hu', hM₂]; ring]
              exact ⟨u' * S (2*n) k, by ring⟩
            have htemp : (g' (n + k) - g' k) * (∏ i ∈ Finset.range k, g' (n + i)) * (∏ i ∈ Finset.range (n - k - 1), g' (k + i + 1)) =
                (g' (n + k) - g' k) * ((∏ i ∈ Finset.range k, g' (n + i)) * (∏ i ∈ Finset.range (n - k - 1), g' (k + i + 1))) := by ring
            rw [htemp]
            exact h_diff.mul_right _

          exact hP_mod.mul_left (Q n)

        have h_goal3 : ∃ t : ℤ, (Q n)^2 - 1 = M * t ∧ Odd t := by

          have h_eq : M * u' = ((2 : ℤ)^(m+1) * u) * (Q n + 1) := by
            rw [hM, ← hu', hb2n, hu]

          have h_cancel : 2 * u' = u * (Q n + 1) := by
            have hM_pow : M = 2 * (2 : ℤ)^(m+1) := by
              rw [hM]; ring
            have h_pow_ne : (2 : ℤ)^(m+1) ≠ 0 := by apply pow_ne_zero; norm_num
            apply mul_left_cancel₀ h_pow_ne
            calc
              (2 : ℤ)^(m+1) * (2 * u') = M * u' := by rw [hM_pow]; ring
              _ = ((2 : ℤ)^(m+1) * u) * (Q n + 1) := h_eq
              _ = (2 : ℤ)^(m+1) * (u * (Q n + 1)) := by ring

          have h_even : 2 ∣ Q n + 1 := by
            have h2_div : 2 ∣ u * (Q n + 1) := by
              rw [← h_cancel]
              exact ⟨u', rfl⟩
            have h2_not_u : ¬ 2 ∣ u := by
              rcases h_odd_u with ⟨a, ha⟩
              intro h; rw [ha] at h; omega
            rcases Int.prime_two.dvd_or_dvd h2_div with (h | h)
            · exact absurd h h2_not_u
            · exact h
          rcases h_even with ⟨t, ht⟩

          have ht_odd : Odd t := by
            rw [ht] at h_cancel
            have h_eq : u' = u * t := by
              have h2 : (2 : ℤ) ≠ 0 := by norm_num
              apply mul_left_cancel₀ h2
              calc
                2 * u' = u * (2 * t) := h_cancel
                _ = 2 * (u * t) := by ring
            rcases h_odd_u with ⟨a, ha⟩
            rcases hu'_odd with ⟨b, hb⟩
            have h_eq' : (2*a+1) * t = 2*b+1 := by
              calc
                (2*a+1) * t = u * t := by rw [ha]
                _ = u' := by rw [← h_eq]
                _ = 2*b+1 := hb
            have : t = 2*(b - a*t) + 1 := by
              linarith
            refine ⟨b - a*t, this⟩

          have hQn_sq_sub_one : (Q n)^2 - 1 = M * (w * t) := by
            calc
              (Q n)^2 - 1 = (Q n - 1) * (Q n + 1) := by ring
              _ = ((2 : ℤ)^(m+1) * w) * (Q n + 1) := by rw [hw]
              _ = ((2 : ℤ)^(m+1) * w) * (2 * t) := by rw [ht]
              _ = (2 : ℤ)^(m+2) * (w * t) := by ring
              _ = M * (w * t) := by rw [hM]
          refine ⟨w * t, hQn_sq_sub_one, ?_⟩
          rcases hw_odd with ⟨a, ha⟩
          rcases ht_odd with ⟨b, hb⟩
          refine ⟨a*(2*b+1) + b, ?_⟩
          rw [ha, hb]; ring

        rcases h_diff_prod with ⟨a, ha⟩
        rcases h_diff_prod2 with ⟨b, hb⟩
        rcases h_goal3 with ⟨t, ht_eq, ht_odd⟩
        have h_total : Q (2*n) - 1 = M * (2*(a + b) + t) := by
          calc
            Q (2*n) - 1 = ((∏ i ∈ s, f' i) - (∏ i ∈ s, g' i)) + ((∏ i ∈ s, g' i) - (Q n)^2) + ((Q n)^2 - 1) := by
              rw [hQ_prod (2*n)]
              ring
            _ = (M₂ * a) + (M₂ * b) + (M * t) := by rw [ha, hb, ht_eq]
            _ = M₂ * (a + b) + M * t := by ring
            _ = (2 * M) * (a + b) + M * t := by rw [hM₂_eq]
            _ = M * (2*(a + b) + t) := by ring
        refine ⟨2*(a + b) + t, h_total, ?_⟩
        rcases ht_odd with ⟨x, hx⟩
        refine ⟨a + b + x, ?_⟩
        rw [hx]; ring
      have h_pow_eq : (2:ℕ)*n = 2^(m+1) := by
        rw [hn]
        ring
      have hA_next' : ∃ u', b (2^(m+1)) = (2 : ℤ)^(m+1+1) * u' ∧ Odd u' := by
        rw [← h_pow_eq]
        exact hA_next
      have hC_next' : ∃ w', Q (2^(m+1)) - 1 = (2 : ℤ)^((m+1)+1) * w' ∧ Odd w' := by
        rw [← h_pow_eq]
        exact hC_next
      exact ⟨hA_next', hC_next'⟩

  rcases h_induction k hk with ⟨hA, hC⟩
  rcases hA with ⟨u, hu, hu_odd⟩
  rcases hC with ⟨w, hw, hw_odd⟩

  set n := 2 ^ k with hn
  have h_pow_eq2 : (2:ℕ)^(k+1) = 2*n := by
    rw [hn]; ring
  have h_main : b (2*n) - 2 * b n = b n * (Q n - 1) := h_main_rel n
  rw [h_pow_eq2]
  rw [h_main]
  rw [hu, hw]

  have h_odd_prod : Odd (u * w) := by
    rcases hu_odd with ⟨a, ha⟩
    rcases hw_odd with ⟨b, hb⟩
    refine ⟨a * (2*b + 1) + b, ?_⟩
    rw [ha, hb]; ring

  have h_pow : (2 : ℤ)^(k+1) * u * ((2 : ℤ)^(k+1) * w) = (2 : ℤ)^(2*k+2) * (u * w) := by
    ring
  rw [h_pow]

  constructor
  · exact dvd_mul_right _ _
  · intro h
    have h2 : (2 : ℤ)^(2*k+3) ∣ (2 : ℤ)^(2*k+2) * (u * w) := h

    have h_factor : (2 : ℤ)^(2*k+3) = (2 : ℤ) * (2 : ℤ)^(2*k+2) := by
      ring
    rw [h_factor] at h2
    have hP : (2 : ℤ)^(2*k+2) ≠ 0 := by
      norm_num
    rcases h2 with ⟨r, hr⟩

    have h_cancel' : u * w = 2 * r := by
      apply mul_left_cancel₀ hP
      calc
        (2 : ℤ)^(2*k+2) * (u * w) = (2 * (2 : ℤ)^(2*k+2)) * r := hr
        _ = (2 : ℤ)^(2*k+2) * (2 * r) := by ring

    have h2_div : 2 ∣ u * w := by
      rw [h_cancel']; exact ⟨r, rfl⟩
    have h_not2_div : ¬ 2 ∣ u * w := by
      rcases h_odd_prod with ⟨s, hs⟩
      intro hd
      rw [hs] at hd

      have h := hd
      omega
    exact h_not2_div h2_div