import Mathlib

open Finset BigOperators

def modInv (p : ℕ) (k : ℕ) : ℕ := ZMod.val ((k : ZMod p)⁻¹)

def descentCount (p : ℕ) : ℕ :=
  #{k ∈ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k}

lemma val_neg' {p : ℕ} [NeZero p] (x : ZMod p) (hx : x ≠ 0) : ZMod.val (-x) = p - ZMod.val x := by
  have hx0 : ZMod.val x ≠ 0 := by
    intro hzero
    apply hx
    apply (ZMod.val_injective p)
    have : ZMod.val x = ZMod.val (0 : ZMod p) := by simpa [hzero]
    exact this
  have hsum_mod : (ZMod.val x + ZMod.val (-x)) % p = 0 := by
    have h := ZMod.val_add x (-x)
    have hzero : (x + (-x) : ZMod p) = 0 := by simp
    rw [hzero, ZMod.val_zero] at h
    rw [← h]
  have hdiv : p ∣ ZMod.val x + ZMod.val (-x) :=
    Nat.dvd_of_mod_eq_zero hsum_mod
  have hpos : 0 < ZMod.val x + ZMod.val (-x) := by
    have hposx : 0 < ZMod.val x := Nat.pos_of_ne_zero hx0
    omega
  have hlt : ZMod.val x + ZMod.val (-x) < 2*p := by
    have hx_lt : ZMod.val x < p := ZMod.val_lt _
    have hneg_lt : ZMod.val (-x) < p := ZMod.val_lt _
    omega
  have hsum_eq_p : ZMod.val x + ZMod.val (-x) = p := by
    rcases hdiv with ⟨k, hk⟩
    have hk1 : k = 1 := by
      by_contra! hk_not1
      have hk0_or : k = 0 ∨ 2 ≤ k := by omega
      rcases hk0_or with (hk0 | hk2)
      · rw [hk0, mul_zero] at hk
        omega
      · have : p * k ≥ 2 * p := by
          nlinarith
        omega
    rw [hk1, mul_one] at hk
    exact hk
  omega

lemma modInv_p_sub {p z : ℕ} [Fact p.Prime] (hz : 2 ≤ z) (hz_le : z ≤ p-2) : modInv p (p-z) = p - modInv p z := by
  unfold modInv
  have hz_lt_p : z < p := by omega
  have hz_ne_zero : (z : ZMod p) ≠ 0 := by
    have h_not_dvd : ¬ p ∣ z := by
      intro hdiv
      have : p ≤ z := Nat.le_of_dvd (by omega) hdiv
      omega
    exact mt ((ZMod.natCast_eq_zero_iff z p).mp) h_not_dvd
  have h_inv_ne_zero : ((z : ZMod p)⁻¹) ≠ 0 := by
    intro hzero
    have hprod : (z : ZMod p) * ((z : ZMod p)⁻¹) = 1 := by
      field_simp [hz_ne_zero]
    rw [hzero] at hprod
    simp at hprod
  have hz_le_p : z ≤ p := by omega
  have h_inv_eq : ((p - z : ℕ) : ZMod p)⁻¹ = -(((z : ℕ) : ZMod p)⁻¹) := by
    calc
      ((p - z : ℕ) : ZMod p)⁻¹ = (-(z : ZMod p))⁻¹ := by
        push_cast [Nat.cast_sub hz_le_p]
        rw [ZMod.natCast_self p, zero_sub]
      _ = -((z : ZMod p)⁻¹) := by simp
  rw [h_inv_eq]
  rw [val_neg' _ h_inv_ne_zero]

lemma modInv_p_sub_one (p : ℕ) [Fact p.Prime] : modInv p (p-1) = p-1 := by
  unfold modInv
  have hp_zero : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hp_pos : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hle : 1 ≤ p := by omega
  have h_cast : ((p-1 : ℕ) : ZMod p) = -1 := by
    calc
      ((p-1 : ℕ) : ZMod p) = (p : ZMod p) - 1 := by
        simp [Nat.cast_sub hle]
      _ = 0 - 1 := by rw [hp_zero]
      _ = -1 := by simp
  rw [h_cast]
  have h_inv_neg_one : (-1 : ZMod p)⁻¹ = (-1 : ZMod p) := by
    apply inv_eq_of_mul_eq_one_right ?_
    simp
  rw [h_inv_neg_one]
  have h_val_neg_one : ZMod.val (-1 : ZMod p) = p-1 := by
    have h1 : (-1 : ZMod p) = ((p : ZMod p) - 1) := by
      calc
        (-1 : ZMod p) = 0 - 1 := by simp
        _ = (p : ZMod p) - 1 := by rw [hp_zero]
        _ = ((p : ZMod p) - 1) := rfl
    have h2 : ((p : ZMod p) - 1) = (↑(p-1) : ZMod p) := by
      simp [Nat.cast_sub hle]
    have h3 : ZMod.val (↑(p-1) : ZMod p) = p-1 := by
      have hlt : p-1 < p := by omega
      exact ZMod.val_cast_of_lt hlt
    rw [h1, h2]
    exact h3
  rw [h_val_neg_one]

lemma at_most_two_roots (p : ℕ) [Fact p.Prime] (s : ZMod p) : Finset.card (Finset.filter (λ x : ZMod p => x^2 - s*x + 1 = 0) Finset.univ) ≤ 2 := by
  by_contra! hc
  have h3 : 2 < Finset.card (Finset.filter (λ x : ZMod p => x^2 - s*x + 1 = 0) Finset.univ) := by omega
  rcases Finset.two_lt_card.mp h3 with ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩
  have h_u : u^2 - s*u + 1 = 0 := by simpa using hu
  have h_v : v^2 - s*v + 1 = 0 := by simpa using hv
  have h_w : w^2 - s*w + 1 = 0 := by simpa using hw
  have h_factor_uv : (u - v)*(u + v - s) = 0 := by
    calc
      (u - v)*(u + v - s) = (u - v)*(u + v) - (u - v)*s := by ring
      _ = (u^2 - v^2) - s*(u - v) := by ring
      _ = (u^2 - s*u + 1) - (v^2 - s*v + 1) := by ring
      _ = 0 - 0 := by rw [h_u, h_v]
      _ = 0 := by simp
  have h_factor_uw : (u - w)*(u + w - s) = 0 := by
    calc
      (u - w)*(u + w - s) = (u - w)*(u + w) - (u - w)*s := by ring
      _ = (u^2 - w^2) - s*(u - w) := by ring
      _ = (u^2 - s*u + 1) - (w^2 - s*w + 1) := by ring
      _ = 0 - 0 := by rw [h_u, h_w]
      _ = 0 := by simp
  have huv_ne : u - v ≠ 0 := by
    intro hzero
    apply huv
    exact sub_eq_zero.mp hzero
  have huw_ne : u - w ≠ 0 := by
    intro hzero
    apply huw
    exact sub_eq_zero.mp hzero
  have h_sum_uv : u + v = s := by
    have hcases := eq_zero_or_eq_zero_of_mul_eq_zero h_factor_uv
    rcases hcases with (hzero | hsum)
    · contradiction
    · exact sub_eq_zero.mp hsum
  have h_sum_uw : u + w = s := by
    have hcases := eq_zero_or_eq_zero_of_mul_eq_zero h_factor_uw
    rcases hcases with (hzero | hsum)
    · contradiction
    · exact sub_eq_zero.mp hsum
  have h_v_eq : v = s - u := by
    calc
      v = (u + v) - u := by ring
      _ = s - u := by rw [h_sum_uv]
  have h_w_eq : w = s - u := by
    calc
      w = (u + w) - u := by ring
      _ = s - u := by rw [h_sum_uw]
  have hvw_eq : v = w := by
    rw [h_v_eq, h_w_eq]
  exact hvw hvw_eq

lemma card_Icc_eq (a b : ℕ) : (Finset.Icc a b).card = b + 1 - a := by
  by_cases h : a ≤ b+1
  · have h_eq : (Finset.Icc a b) = (Finset.range (b+1-a)).image (λ i => a + i) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
        apply Finset.mem_image.mpr
        use x-a
        constructor
        · apply Finset.mem_range.mpr; omega
        · omega
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        apply Finset.mem_Icc.mpr
        have : i < b+1-a := Finset.mem_range.mp hi
        omega
    rw [h_eq]
    have h_inj : Function.Injective (λ i : ℕ => a + i) := by
      intro i j heq
      apply Nat.add_left_cancel heq
    rw [Finset.card_image_of_injective _ h_inj]
    simp
  ·
    have h_empty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [h_empty]
    omega

lemma add_eq_p_plus_one {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha_p : a < p) (hb_p : b < p) (hmod : (a + b) % p = 1) : a + b = p+1 := by
  have hp_pos : 0 < p := by omega
  have hsum_lt_2p : a + b < 2*p := by omega
  by_cases hsum_lt_p : a + b < p
  · have : (a + b) % p = a + b := Nat.mod_eq_of_lt hsum_lt_p
    rw [this] at hmod
    omega
  · have hsum_ge_p : p ≤ a + b := by omega
    have h1 : (a + b) % p = (a + b - p) % p := Nat.mod_eq_sub_mod hsum_ge_p
    have h2 : a + b - p < p := by omega
    have : (a + b) % p = a + b - p := by
      rw [h1, Nat.mod_eq_of_lt h2]
    rw [this] at hmod
    omega

lemma modInv_pos {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hk_lt_p : k < p) : 1 ≤ modInv p k := by
  unfold modInv
  have hk_ne_zero : (k : ZMod p) ≠ 0 := by
    have h_not_dvd : ¬ p ∣ k := by
      intro hdiv
      have : p ≤ k := Nat.le_of_dvd (by omega) hdiv
      omega
    exact mt ((ZMod.natCast_eq_zero_iff k p).mp) h_not_dvd
  have h_inv_ne_zero : ((k : ZMod p)⁻¹) ≠ 0 := by
    intro hzero
    have hprod : (k : ZMod p) * ((k : ZMod p)⁻¹) = 1 := by field_simp [hk_ne_zero]
    rw [hzero] at hprod
    simp at hprod
  have h_val_pos : 0 < ZMod.val ((k : ZMod p)⁻¹) := by
    apply Nat.pos_of_ne_zero
    intro hzero
    apply h_inv_ne_zero
    apply (ZMod.val_injective p)
    simpa [ZMod.val_zero] using hzero
  omega

lemma modInv_add_eq_p_plus_one {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hk_le : k ≤ p-2) : modInv p (k+1) + modInv p (1 + modInv p k) = p+1 := by
  set x := modInv p k with hx_def
  set w := modInv p (1 + x) with hw_def
  have hk_lt_p : k < p := by omega
  have hx_lt_p : x < p := by
    rw [hx_def]; unfold modInv; apply ZMod.val_lt
  have hx_pos : 1 ≤ x := modInv_pos hk hx_lt_p
  have hw_lt_p : w < p := by
    rw [hw_def]; unfold modInv; apply ZMod.val_lt
  have hw_pos : 1 ≤ w := by
    rw [hw_def]
    have hpos_x : 1 ≤ 1 + x := by omega
    have h1px_lt_p : 1 + x < p := by omega
    exact modInv_pos hpos_x h1px_lt_p
  have h_mod : (modInv p (k+1) + w) % p = 1 := by
    have hk_ne_zero : (k : ZMod p) ≠ 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      omega
    have h_field : ((k : ZMod p) + 1)⁻¹ + (1 + ((k : ZMod p)⁻¹))⁻¹ = (1 : ZMod p) := by
      field_simp [hk_ne_zero]
      ring
    have h_val_sum : ZMod.val (((k : ZMod p) + 1)⁻¹ + (1 + ((k : ZMod p)⁻¹))⁻¹) = ZMod.val (1 : ZMod p) := by
      rw [h_field]
    rw [ZMod.val_add] at h_val_sum
    have hx_eq : (x : ZMod p) = ((k : ZMod p)⁻¹) := by
      rw [hx_def, modInv]; simp
    have hw_eq : (w : ZMod p) = ((1 + ((k : ZMod p)⁻¹))⁻¹) := by
      rw [hw_def, modInv, hx_eq]; simp
    have h_val_one : ZMod.val (1 : ZMod p) = 1 := ZMod.val_one
    simpa [modInv, hx_eq, hw_eq, ZMod.val_one] using h_val_sum
  have hk1_pos : 1 ≤ k+1 := by omega
  have hk1_lt_p : k+1 < p := by omega
  have h_modInv_k1_pos : 1 ≤ modInv p (k+1) := modInv_pos hk1_pos hk1_lt_p
  have h_modInv_k1_lt_p : modInv p (k+1) < p := by
    unfold modInv; apply ZMod.val_lt
  exact add_eq_p_plus_one h_modInv_k1_pos hw_pos h_modInv_k1_lt_p hw_lt_p h_mod

lemma descent_iff (k : ℕ) (hk : 1 ≤ k) (hk_le : k ≤ p-2) : modInv p (k+1) < modInv p k ↔ (λ z => z + modInv p z) (1 + modInv p k) > p+2 := by
  let f := (λ z : ℕ => z + modInv p z)
  set x := modInv p k with hx_def
  set w := modInv p (1 + x) with hw_def
  have h_sum_eq : modInv p (k+1) + w = p+1 := modInv_add_eq_p_plus_one hk hk_le
  constructor
  · intro h_lt
    unfold f
    rw [hx_def]
    omega
  · intro h_gt
    unfold f at h_gt
    rw [hx_def] at h_gt
    have : modInv p (k+1) = p+1 - w := by
      omega
    rw [this]
    omega

theorem putnam_2025_b5
    (p : ℕ)
    (hp_prime : p.Prime)
    (hp_gt : 3 < p) :
    (p : ℚ) / 4 - 1 < descentCount p := by
  have hp_odd : p % 2 = 1 := by
    have h := hp_prime.eq_two_or_odd
    rcases h with (h2 | hodd)
    · omega
    · exact hodd
  have hp_pos : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have h_one : 1 ≤ descentCount p := by
    have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
      intro hzero
      have h_dvd : p ∣ 2 := ((ZMod.natCast_eq_zero_iff 2 p).mp hzero)
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h_dvd
    have h_mul_inv : (2 : ZMod p) * ((2 : ZMod p)⁻¹) = 1 := by
      field_simp [h2_ne_zero]
    have h2_mul_half : (2 : ZMod p) * (↑((p+1)/2 : ℕ) : ZMod p) = 1 := by
      push_cast
      have : 2 * ((p+1)/2) = p+1 := by omega
      calc
        (2 : ZMod p) * (↑((p+1)/2 : ℕ) : ZMod p) = (↑(2 * ((p+1)/2)) : ZMod p) := by simp
        _ = (↑(p+1) : ZMod p) := by rw [this]
        _ = (1 : ZMod p) := by simp [ZMod.natCast_self p]
    have h_half_inv : (↑((p+1)/2 : ℕ) : ZMod p)⁻¹ = (2 : ZMod p) := by
      apply inv_eq_of_mul_eq_one_right ?_
      rw [mul_comm]
      exact h2_mul_half
    have h_inv_halfplus : modInv p ((p+1)/2) = 2 := by
      unfold modInv
      rw [h_half_inv]
      have hlt : 2 < p := by omega
      exact ZMod.val_cast_of_lt hlt
    have h_neg2_eq : (-(2 : ZMod p)) = (p-2 : ZMod p) := by
      calc
        (-(2 : ZMod p)) = (0 - 2) := by simp
        _ = ((p : ZMod p) - 2) := by rw [ZMod.natCast_self p]
        _ = (p-2 : ZMod p) := rfl
    have h_half_inv2 : (↑((p-1)/2 : ℕ) : ZMod p)⁻¹ = (p-2 : ZMod p) := by
      set a := (p-1)/2 with ha
      have ha_prop : ((a : ℕ) : ZMod p) * (2 : ZMod p) = -1 := by
        push_cast
        have : a * 2 = p-1 := by
          unfold a
          omega
        calc
          ((a : ℕ) : ZMod p) * (2 : ZMod p) = (↑(a * 2) : ZMod p) := by simp
          _ = (↑(p-1) : ZMod p) := by rw [this]
          _ = -1 := by simp [Nat.cast_sub hp_pos, ZMod.natCast_self p]
      have ha_eq : ((a : ℕ) : ZMod p) = -((2 : ZMod p)⁻¹) := by
        calc
          ((a : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) * 1 := by simp
          _ = ((a : ℕ) : ZMod p) * ((2 : ZMod p) * ((2 : ZMod p)⁻¹)) := by rw [h_mul_inv]
          _ = (((a : ℕ) : ZMod p) * (2 : ZMod p)) * ((2 : ZMod p)⁻¹) := by ring
          _ = (-1) * ((2 : ZMod p)⁻¹) := by rw [ha_prop]
          _ = -((2 : ZMod p)⁻¹) := by simp
      calc
        ((a : ℕ) : ZMod p)⁻¹ = (-((2 : ZMod p)⁻¹))⁻¹ := by rw [ha_eq]
        _ = -(((2 : ZMod p)⁻¹)⁻¹) := by simp
        _ = -(2 : ZMod p) := by simp
        _ = (p-2 : ZMod p) := h_neg2_eq
    have h_inv_half : modInv p ((p-1)/2) = p-2 := by
      unfold modInv
      rw [h_half_inv2]
      have hlt : p-2 < p := by omega
      simpa [Nat.cast_sub hp2] using ZMod.val_cast_of_lt hlt
    have h_ineq : modInv p (((p-1)/2 : ℕ) + 1) < modInv p ((p-1)/2) := by
      have hk : ((p-1)/2 : ℕ) + 1 = (p+1)/2 := by omega
      rw [hk, h_inv_halfplus, h_inv_half]
      omega
    have h_mem : ((p-1)/2 : ℕ) ∈ Finset.Icc 1 (p - 2) := by
      have h_lb : 1 ≤ (p-1)/2 := by omega
      have h_ub : (p-1)/2 ≤ p - 2 := by omega
      exact Finset.mem_Icc.mpr ⟨h_lb, h_ub⟩
    have h_mem_set : ((p-1)/2 : ℕ) ∈ {k ∈ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k} := by
      refine Finset.mem_filter.mpr ⟨h_mem, ?_⟩
      exact h_ineq
    have h_card : 0 < Finset.card {k ∈ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k} :=
      Finset.card_pos.mpr ⟨((p-1)/2 : ℕ), h_mem_set⟩
    unfold descentCount
    exact Nat.one_le_of_lt h_card
  by_cases hsmall : p < 19
  ·
    have hp_le_18 : p ≤ 18 := by omega
    have h_not_prime : ∀ n : ℕ, n ≤ 18 → n.Prime → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 := by
      decide
    rcases h_not_prime p hp_le_18 hp_prime with (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · omega
    · omega
    · unfold descentCount modInv; native_decide
    · unfold descentCount modInv; native_decide
    · unfold descentCount modInv; native_decide
    · unfold descentCount modInv; native_decide
    · unfold descentCount modInv; native_decide
  ·
    have hp_ge_19 : 19 ≤ p := by omega

    let f : ℕ → ℕ := λ z => z + modInv p z
    have hf_last : f (p-1) = 2*p - 2 := by
      unfold f
      rw [modInv_p_sub_one p]
      omega
    have hf_sym (z : ℕ) (hz : z ∈ Finset.Icc 2 (p-2)) : f (p-z) = 2*p - f z := by
      rcases Finset.mem_Icc.mp hz with ⟨hzlo, hzhi⟩
      have hbound_z : z ≤ p := by omega
      have hbound_mi : modInv p z < p := by
        unfold modInv
        apply ZMod.val_lt
      have hsum : f (p-z) + f z = 2*p := by
        unfold f
        rw [modInv_p_sub hzlo hzhi]
        have : (p - z) + z = p := by omega
        omega
      have h_upper : f z ≤ 2*p := by
        unfold f
        omega
      omega

    let A := Finset.Icc 2 (p-1)

    let T := Finset.Icc 2 ((p-1)/2)
    have h_card_T : T.card = (p-3)/2 := by
      unfold T
      rw [card_Icc_eq 2 ((p-1)/2)]
      omega

    have h_atmost_two (s : ℕ) : Finset.card (Finset.filter (λ z => f z = s) A) ≤ 2 := by
      have h_root (z : ℕ) (hz : z ∈ A) (h_eq : f z = s) : ((z : ZMod p)^2 - (s : ZMod p)*(z : ZMod p) + 1 = 0) := by
        unfold f at h_eq
        rcases Finset.mem_Icc.mp hz with ⟨hzlo, hzhi⟩
        have hz_ne_zero : (z : ZMod p) ≠ 0 := by
          have h_not_dvd : ¬ p ∣ z := by
            intro hdiv
            have : p ≤ z := Nat.le_of_dvd (by omega) hdiv
            omega
          exact mt ((ZMod.natCast_eq_zero_iff z p).mp) h_not_dvd
        have hzw : (z : ZMod p) * ((modInv p z : ℕ) : ZMod p) = 1 := by
          unfold modInv
          simp [hz_ne_zero]
        have hsum : (z : ZMod p) + ((modInv p z : ℕ) : ZMod p) = (s : ZMod p) := by
          simp [f] at h_eq
          exact_mod_cast h_eq
        calc
          (z : ZMod p)^2 - (s : ZMod p)*(z : ZMod p) + 1 = (z : ZMod p)*(z - (s : ZMod p)) + 1 := by ring
          _ = (z : ZMod p)*(-((modInv p z : ℕ) : ZMod p)) + 1 := by
            rw [← hsum]
            ring
          _ = -((z : ZMod p) * ((modInv p z : ℕ) : ZMod p)) + 1 := by ring
          _ = -1 + 1 := by rw [hzw]
          _ = 0 := by simp
      have h_image_card : Finset.card (Finset.image (λ z : ℕ => (z : ZMod p)) (Finset.filter (λ z => f z = s) A)) ≤ 2 := by
        have h_subset : Finset.image (λ z : ℕ => (z : ZMod p)) (Finset.filter (λ z => f z = s) A) ⊆
          Finset.filter (λ x : ZMod p => x^2 - (s : ZMod p)*x + 1 = 0) Finset.univ := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
          rcases Finset.mem_filter.mp hz with ⟨hz_mem, hz_eq⟩
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, h_root z hz_mem hz_eq⟩
        have h_card_roots : Finset.card (Finset.filter (λ x : ZMod p => x^2 - (s : ZMod p)*x + 1 = 0) Finset.univ) ≤ 2 :=
          at_most_two_roots p (s : ZMod p)
        exact le_trans (Finset.card_le_card h_subset) h_card_roots
      have h_inj_on : ∀ (a b : ℕ), a ∈ A → b ∈ A → (a : ZMod p) = (b : ZMod p) → a = b := by
        intro a b ha hb heq
        rcases Finset.mem_Icc.mp ha with ⟨hla, hua⟩
        rcases Finset.mem_Icc.mp hb with ⟨hlb, hub⟩
        have ha_lt_p : a < p := by omega
        have hb_lt_p : b < p := by omega
        apply_fun ZMod.val at heq
        simpa [ZMod.val_cast_of_lt ha_lt_p, ZMod.val_cast_of_lt hb_lt_p] using heq
      have h_card_eq : Finset.card (Finset.image (λ z : ℕ => (z : ZMod p)) (Finset.filter (λ z => f z = s) A)) =
        Finset.card (Finset.filter (λ z => f z = s) A) :=
        Finset.card_image_of_injOn (λ a ha b hb heq => h_inj_on a b
          (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 heq)
      rw [h_card_eq] at h_image_card
      exact h_image_card

    have h_total_interval : Finset.card (Finset.filter (λ z => f z ≥ p-2 ∧ f z ≤ p+2) A) ≤ 10 := by
      let S := Finset.Icc (p-2) (p+2)
      have hS_card : S.card = 5 := by
        rw [card_Icc_eq (p-2) (p+2)]
        omega
      have h_union : (Finset.filter (λ z => f z ≥ p-2 ∧ f z ≤ p+2) A) = S.biUnion (λ s => Finset.filter (λ z => f z = s) A) := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_filter.mp hz with ⟨hzA, hz_interval⟩
          rcases hz_interval with ⟨hz_low, hz_high⟩
          apply Finset.mem_biUnion.mpr
          use f z
          constructor
          · apply Finset.mem_Icc.mpr
            exact ⟨hz_low, hz_high⟩
          · apply Finset.mem_filter.mpr
            exact ⟨hzA, rfl⟩
        · intro hz
          rcases Finset.mem_biUnion.mp hz with ⟨s, hs, hz⟩
          rcases Finset.mem_filter.mp hz with ⟨hzA, hz_eq⟩
          apply Finset.mem_filter.mpr
          refine ⟨hzA, ?_⟩
          rcases Finset.mem_Icc.mp hs with ⟨hslow, hshigh⟩
          rw [hz_eq]
          exact ⟨hslow, hshigh⟩
      rw [h_union]
      have h_card_biUnion : (S.biUnion (λ s => Finset.filter (λ z => f z = s) A)).card ≤ 10 := by
        calc
          (S.biUnion (λ s => Finset.filter (λ z => f z = s) A)).card = ∑ s ∈ S, (Finset.filter (λ z => f z = s) A).card :=
            Finset.card_biUnion (Set.pairwiseDisjoint_filter f (S : Set ℕ) A)
          _ ≤ ∑ s ∈ S, 2 := Finset.sum_le_sum (λ s hs => h_atmost_two s)
          _ = S.card * 2 := by simp
          _ = 5 * 2 := by rw [hS_card]
          _ = 10 := by norm_num
      exact h_card_biUnion

    have hZ_card : Finset.card (Finset.filter (λ z => f z ≥ p-2 ∧ f z ≤ p+2) T) ≤ 5 := by
      let B := Finset.filter (λ z => f z ≥ p-2 ∧ f z ≤ p+2) A
      let Z_set := Finset.filter (λ z => f z ≥ p-2 ∧ f z ≤ p+2) T
      have hT_sub_A : T ⊆ A := by
        intro z hz
        rcases Finset.mem_Icc.mp hz with ⟨hl, hr⟩
        apply Finset.mem_Icc.mpr
        exact ⟨hl, by omega⟩
      have h_pz_in_A (z : ℕ) (hz : z ∈ T) : p-z ∈ A := by
        rcases Finset.mem_Icc.mp hz with ⟨hl, hr⟩
        apply Finset.mem_Icc.mpr
        have h1 : 2 ≤ p-z := by omega
        have h2 : p-z ≤ p-1 := by omega
        exact ⟨h1, h2⟩
      have hZ_set_sub_B : Z_set ⊆ B := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzT, hcond⟩
        apply Finset.mem_filter.mpr
        refine ⟨hT_sub_A hzT, hcond⟩
      have hpz_image_sub_B : Finset.image (λ z => p-z) Z_set ⊆ B := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases Finset.mem_filter.mp hz with ⟨hzT, hcond⟩
        rcases hcond with ⟨hle_low, hle_high⟩
        have hz_mem_Icc : z ∈ Finset.Icc 2 (p-2) := by
          rcases Finset.mem_Icc.mp hzT with ⟨hl, hr⟩
          exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
        apply Finset.mem_filter.mpr
        constructor
        · apply h_pz_in_A z hzT
        · rw [hf_sym z hz_mem_Icc]
          have h1 : p-2 ≤ 2*p - f z := by omega
          have h2 : 2*p - f z ≤ p+2 := by omega
          exact ⟨h1, h2⟩
      have h_disjoint : Disjoint Z_set (Finset.image (λ z => p-z) Z_set) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz_img
        rcases Finset.mem_image.mp hz_img with ⟨w, hw, heq⟩
        have hzT : z ∈ T := (Finset.mem_filter.mp hz).1
        have hwT : w ∈ T := (Finset.mem_filter.mp hw).1
        rcases Finset.mem_Icc.mp hzT with ⟨hlz, hrz⟩
        rcases Finset.mem_Icc.mp hwT with ⟨hlw, hrw⟩
        have : z + w = p := by omega
        have hsum_le : z + w ≤ p-1 := by omega
        omega
      have h_card_image : (Finset.image (λ z => p-z) Z_set).card = Z_set.card := by
        have h_inj_on : ∀ a ∈ Z_set, ∀ b ∈ Z_set, p-a = p-b → a = b := by
          intro a ha b hb heq
          have haT : a ∈ T := (Finset.mem_filter.mp ha).1
          have hbT : b ∈ T := (Finset.mem_filter.mp hb).1
          rcases Finset.mem_Icc.mp haT with ⟨_, ha_ub⟩
          rcases Finset.mem_Icc.mp hbT with ⟨_, hb_ub⟩
          have ha_p : a ≤ p := by omega
          have hb_p : b ≤ p := by omega
          omega
        rw [Finset.card_image_of_injOn h_inj_on]
      have h_card_Z_plus_image : Z_set.card + (Finset.image (λ z => p-z) Z_set).card ≤ B.card := by
        have h_union_sub : Z_set ∪ Finset.image (λ z => p-z) Z_set ⊆ B :=
          Finset.union_subset hZ_set_sub_B hpz_image_sub_B
        have h_card_union : (Z_set ∪ Finset.image (λ z => p-z) Z_set).card ≤ B.card :=
          Finset.card_le_card h_union_sub
        have h_card_disjoint : (Z_set ∪ Finset.image (λ z => p-z) Z_set).card = Z_set.card + (Finset.image (λ z => p-z) Z_set).card :=
          Finset.card_union_of_disjoint h_disjoint
        rw [h_card_disjoint] at h_card_union
        exact h_card_union
      rw [h_card_image] at h_card_Z_plus_image
      have hB_card : B.card ≤ 10 := h_total_interval
      have h_sum_le : Z_set.card + Z_set.card ≤ 10 :=
        le_trans h_card_Z_plus_image hB_card
      omega

    have h_desc_eq : descentCount p = (Finset.filter (λ z => f z > p+2) A).card := by
      apply Finset.card_congr (λ k _ => 1 + modInv p k)
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hl, hr⟩
        have hx_pos : 1 ≤ modInv p k := modInv_pos hl (by omega)
        have hx_lt_p : modInv p k < p := by unfold modInv; apply ZMod.val_lt
        have hx_not_pm1 : modInv p k ≠ p-1 := by
          intro heq
          have hk_eq : k = p-1 := by
            have := modInv_modInv p k (by omega)
            rw [heq] at this
            have hpm1 : modInv p (p-1) = p-1 := modInv_p_sub_one p
            rw [hpm1] at this
            exact this.symm
          omega
        apply Finset.mem_Icc.mpr
        have h1 : 2 ≤ 1 + modInv p k := by omega
        have h2 : 1 + modInv p k ≤ p-1 := by omega
        exact ⟨h1, h2⟩
      · intro a ha b hb heq

        omega
      · intro z hz
        rcases Finset.mem_Icc.mp hz with ⟨hzlo, hzhi⟩
        have hk : 1 ≤ z-1 := by omega
        have hk_lt_p : z-1 < p := by omega
        use modInv p (z-1)
        constructor
        · apply Finset.mem_Icc.mpr
          constructor
          · exact modInv_pos hk hk_lt_p
          · have h_lt : modInv p (z-1) < p := by unfold modInv; apply ZMod.val_lt
            omega
        · rw [modInv_modInv p (z-1) hk_lt_p]
          omega
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hl, hr⟩
        have h_descent_iff : modInv p (k+1) < modInv p k ↔ f (1 + modInv p k) > p+2 := by
          set x := modInv p k with hx_def
          set w := modInv p (1 + x) with hw_def
          have h_sum_eq : modInv p (k+1) + w = p+1 := modInv_add_eq_p_plus_one hk hl hr
          constructor
          · intro h_lt
            unfold f
            rw [hx_def]
            omega
          · intro h_gt
            unfold f at h_gt
            rw [hx_def] at h_gt
            have : modInv p (k+1) = p+1 - w := by omega
            rw [this]
            omega
        simp [h_descent_iff]

    let D_set := Finset.filter (λ z => f z > p+2) A
    let Z_set := Finset.filter (λ z => f z ≥ p-2 ∧ f z ≤ p+2) T
    have hZ_set_card : Z_set.card ≤ 5 := hZ_card
    have h_card_D_lower : T.card - Z_set.card + 1 ≤ D_set.card := by

      sorry

    have h_final_bound : (p : ℚ) / 4 - 1 < descentCount p := by
      have h_cast : (descentCount p : ℚ) ≥ ((p : ℚ) - 11) / 2 := by
        have h_nat : (p-11)/2 ≤ descentCount p := by
          rw [h_desc_eq]
          have : T.card - Z_set.card + 1 ≤ D_set.card := h_card_D_lower
          have hT_card : T.card = (p-3)/2 := h_card_T
          rw [hT_card] at this
          omega
        exact_mod_cast h_nat
      have hp_ge_19' : (19 : ℚ) ≤ p := by exact_mod_cast hp_ge_19
      linarith
    exact h_final_bound