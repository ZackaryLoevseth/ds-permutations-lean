module

public import DS.Bell

@[expose] public section

open Filter Topology

namespace DS

/-! ### Upper bound -/

lemma harm_le (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ Finset.range (s + 1), (1 : ℝ) / (max g 1 : ℕ) ≤ 2 + Real.log s := by
  induction s, hs using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]; norm_num
  | succ s hs ih =>
    rw [Finset.sum_range_succ]
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have e : max (s + 1) 1 = s + 1 := by omega
    rw [e]
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((s + 1 : ℕ) : ℝ) / s) (by positivity)
    rw [Real.log_div (by positivity) hs0.ne'] at h1
    have h2 : 1 - (((s + 1 : ℕ) : ℝ) / s)⁻¹ = 1 / ((s + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [h2] at h1
    linarith

lemma K_le (s : ℕ) (hs : 1 ≤ s) :
    ((∑ g ∈ Finset.range s, 2 * s * (s / max g 1 + 1) : ℕ) : ℝ) ≤
      2 * (s : ℝ) ^ 2 * (3 + Real.log s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := harm_le s hs
  rw [Finset.sum_range_succ] at h1
  have h2 : (0 : ℝ) ≤ 1 / (max s 1 : ℕ) := by positivity
  push_cast [Nat.cast_sum]
  calc ∑ g ∈ Finset.range s, 2 * (s : ℝ) * (((s / max g 1 : ℕ) : ℝ) + 1)
      ≤ ∑ g ∈ Finset.range s, 2 * (s : ℝ) * ((s : ℝ) * (1 / (max g 1 : ℕ)) + 1) := by
        refine Finset.sum_le_sum fun g _ => ?_
        have : ((s / max g 1 : ℕ) : ℝ) ≤ (s : ℝ) * (1 / (max g 1 : ℕ)) := by
          rw [mul_one_div]; exact Nat.cast_div_le
        gcongr
    _ = 2 * s * (s * ∑ g ∈ Finset.range s, (1 : ℝ) / (max g 1 : ℕ) + s) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ 2 * s * (s * (2 + Real.log s) + s) := by gcongr; linarith
    _ = _ := by ring

lemma eM_le_rate {n m : ℕ} (hm : m < n) (hL3 : 3 ≤ Real.log n)
    (hbig : 64 * Real.log n ^ 3 ≤ Real.exp (Real.log n / 8)) :
    (eM n m : ℝ) ≤ (48 * n / Real.log n) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hN0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set L := Real.log n with hL
  have hL0 : 0 < L := by linarith
  have hNe : (n : ℝ) = Real.exp L := (Real.exp_log hN0).symm
  set M : ℝ := ((m + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by positivity
  have hMn : M ≤ n := by rw [hM]; exact_mod_cast hm
  have hle : (eM n m : ℝ) ≤ M ^ n := by rw [hM]; exact_mod_cast eM_le n m
  by_cases hcase : M ≤ n / L
  · refine hle.trans ?_
    gcongr
    refine hcase.trans ?_
    gcongr
    linarith
  rw [not_le] at hcase
  set E := Real.exp (L / 4) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE4 : E ^ 4 = n := by rw [hE, ← Real.exp_nat_mul, hNe]; congr 1; push_cast; ring
  -- `s` is about `n^(1/4)`
  obtain ⟨s, hs1, hsE, hEs, hs3⟩ : ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ E ∧ E ≤ 2 * s ∧ s ^ 3 ≤ n := by
    have a1 := Nat.sqrt_le' n
    have a2 := Nat.sqrt_le' (Nat.sqrt n)
    have a3 := Nat.lt_succ_sqrt' n
    have a4 := Nat.lt_succ_sqrt' (Nat.sqrt n)
    set r := Nat.sqrt n
    set s := Nat.sqrt r
    have hs1 : 1 ≤ s := by
      by_contra h
      have hs0 : s = 0 := by omega
      rw [hs0] at a4
      have hr0 : r = 0 := by simp at a4; omega
      rw [hr0] at a3
      simp at a3
      omega
    have b1 : s ^ 4 ≤ n := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ ≤ r ^ 2 := Nat.pow_le_pow_left a2 2
        _ ≤ n := a1
    have b2 : n < (s + 1) ^ 4 := by
      calc n < (r + 1) ^ 2 := a3
        _ ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left a4 2
        _ = (s + 1) ^ 4 := by ring
    refine ⟨s, hs1, ?_, ?_, (Nat.pow_le_pow_right hs1 (by norm_num)).trans b1⟩
    · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [hE4]; exact_mod_cast b1
    · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [hE4]
      have : n ≤ (2 * s) ^ 4 := b2.le.trans (Nat.pow_le_pow_left (by omega) 4)
      exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  -- `t` pairs of runs
  set t := (m + 1) / 2 with ht
  have ht1 : 2 * t ≤ m + 1 := by omega
  have ht2 : M ≤ 2 * t + 1 := by
    have : m + 1 ≤ 2 * t + 1 := by omega
    rw [hM]; exact_mod_cast this
  have hexp : 64 * L ^ 3 ≤ E ^ 3 := by
    refine hbig.trans ?_
    rw [hE, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  have hNL : 576 * E ≤ n / L := by
    rw [le_div_iff₀ hL0, ← hE4]
    have h1 : 576 * L ≤ 64 * L ^ 3 := by nlinarith [sq_nonneg (L - 3), mul_pos hL0 hL0]
    calc 576 * E * L = E * (576 * L) := by ring
      _ ≤ E * E ^ 3 := by gcongr; exact h1.trans hexp
      _ = E ^ 4 := by ring
  have hst : (s : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hs0 hst
  have ht3 : M ≤ 3 * t := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    linarith
  -- intervals and groups
  set l := n / s + 1 with hl
  set g := t / s + 1 with hg
  have hnl : n ≤ s * l := (Nat.lt_mul_div_succ n (by omega)).le
  have htg : t ≤ s * g := (Nat.lt_mul_div_succ t (by omega)).le
  have hl2 : (l : ℝ) ≤ 2 * n / s := by
    have h1 : ((n / s : ℕ) : ℝ) ≤ n / s := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ n / s := by
      rw [le_div_iff₀ hs0, one_mul]
      have : s ≤ n := (Nat.le_self_pow (by norm_num) s).trans hs3
      exact_mod_cast this
    have h3 : 2 * (n : ℝ) / s = n / s + n / s := by ring
    rw [hl, h3]; push_cast; linarith
  have hg2 : (g : ℝ) ≤ 2 * t / s := by
    have h1 : ((t / s : ℕ) : ℝ) ≤ t / s := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ t / s := by rwa [le_div_iff₀ hs0, one_mul]
    have h3 : 2 * (t : ℝ) / s = t / s + t / s := by ring
    rw [hg, h3]; push_cast; linarith
  have hlogs : Real.log s ≤ L / 4 := by
    have := Real.log_le_log hs0 hsE
    rwa [hE, Real.log_exp] at this
  have hK : ((∑ g ∈ Finset.range s, 2 * s * (s / max g 1 + 1) : ℕ) : ℝ) ≤ 4 * (s : ℝ) ^ 2 * L := by
    refine (K_le s hs1).trans ?_
    have : 3 + Real.log s ≤ 2 * L := by linarith
    calc 2 * (s : ℝ) ^ 2 * (3 + Real.log s) ≤ 2 * (s : ℝ) ^ 2 * (2 * L) := by gcongr
      _ = _ := by ring
  have hNC := card_NC (n := n) (t := t) (s := s) (l := l) (g := g) hnl htg (Nat.succ_pos _) (Nat.succ_pos _)
    (Y := 8 * s * L) (by positivity) (by
      calc (g : ℝ) * _ ≤ (2 * t / s) * (4 * (s : ℝ) ^ 2 * L) :=
          mul_le_mul hg2 hK (Nat.cast_nonneg _) (by positivity)
        _ = 8 * s * L * t := by
          have hs' : (s : ℝ) ≠ 0 := hs0.ne'
          have : (2 * (t : ℝ) / s) * (4 * (s : ℝ) ^ 2 * L) = 8 * L * t * ((s : ℝ) ^ 2 / s) := by ring
          rw [this, sq, mul_div_assoc, div_self hs', mul_one]; ring)
  -- the base of the power
  have hbase : 8 * s * L * (l : ℝ) ^ 2 ≤ M ^ 2 * Real.exp (-(L / 8)) := by
    have h1 : 8 * s * L * (l : ℝ) ^ 2 ≤ 8 * s * L * (2 * n / s) ^ 2 := by gcongr
    have h2 : 8 * s * L * (2 * (n : ℝ) / s) ^ 2 = 32 * L * n ^ 2 / s := by field_simp; ring
    have h3 : 32 * L * (n : ℝ) ^ 2 / s ≤ 64 * L * n ^ 2 / E := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      have : 0 ≤ 32 * L * (n : ℝ) ^ 2 := by positivity
      nlinarith
    have h4 : (n : ℝ) ≤ L * M := by
      rw [div_lt_iff₀ hL0] at hcase; linarith
    have h5 : 64 * L * (n : ℝ) ^ 2 / E ≤ 64 * L * (L * M) ^ 2 / E := by gcongr
    have h6 : 64 * L * (L * M) ^ 2 / E = M ^ 2 * (64 * L ^ 3 / E) := by ring
    have h7 : 64 * L ^ 3 / E ≤ Real.exp (-(L / 8)) := by
      rw [div_le_iff₀ (by positivity), hE, ← Real.exp_add]
      refine hbig.trans (Real.exp_le_exp.2 ?_)
      linarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h3
      _ ≤ _ := h5
      _ = _ := h6
      _ ≤ _ := by gcongr
  have h2tn : 2 * t ≤ n := by omega
  have hmain : (eM n m : ℝ) ≤ 2 ^ n * (M * Real.exp (-(L * M / (24 * n)))) ^ n := by
    have h1 : (eM n m : ℝ) ≤ _ :=
      Nat.cast_le.2 (eM_le_NC (n := n) (m := m) (t := t) ht1)
    rw [Nat.cast_mul, Nat.cast_pow, ← hM] at h1
    calc (eM n m : ℝ) ≤ _ := h1
      _ ≤ (2 ^ (s ^ 3) * (8 * s * L * (l : ℝ) ^ 2) ^ t) * M ^ (n - 2 * t) :=
          mul_le_mul_of_nonneg_right hNC (by positivity)
      _ ≤ (2 ^ n * (M ^ 2 * Real.exp (-(L / 8))) ^ t) * M ^ (n - 2 * t) := by
          gcongr
          norm_num
      _ = 2 ^ n * (M ^ n * Real.exp (-(L / 8)) ^ t) := by
          have : M ^ n = (M ^ 2) ^ t * M ^ (n - 2 * t) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [this, mul_pow]; ring
      _ ≤ 2 ^ n * (M ^ n * Real.exp (-(L * M / (24 * n))) ^ n) := by
          gcongr
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) * -(L * M / (24 * n)) = -(L * M / 24) := by field_simp
          rw [this]
          nlinarith
      _ = _ := by rw [mul_pow]
  refine hmain.trans ?_
  rw [← mul_pow]
  gcongr
  have hz : L * M / (24 * n) ≤ Real.exp (L * M / (24 * n)) := by
    have := Real.add_one_le_exp (L * M / (24 * n)); linarith
  have h1 : L * M / (24 * n) * Real.exp (-(L * M / (24 * n))) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hz
  calc 2 * (M * Real.exp (-(L * M / (24 * n))))
      = 48 * n / L * (L * M / (24 * n) * Real.exp (-(L * M / (24 * n)))) := by field_simp; ring
    _ ≤ 48 * n / L * 1 := by gcongr
    _ = _ := mul_one _

lemma aTot_le_rate {n : ℕ} (hn : 1 ≤ n) (hL3 : 3 ≤ Real.log n)
    (hbig : 64 * Real.log n ^ 3 ≤ Real.exp (Real.log n / 8)) :
    (aTot n : ℝ) ≤ (96 * n / Real.log n) ^ n := by
  have hL0 : 0 < Real.log n := by linarith
  rw [aTot_eq_sum hn]
  push_cast
  calc ∑ m ∈ Finset.range n, (eM n m : ℝ)
      ≤ ∑ m ∈ Finset.range n, (48 * n / Real.log n) ^ n :=
        Finset.sum_le_sum fun m hm => eM_le_rate (Finset.mem_range.1 hm) hL3 hbig
    _ = n * (48 * n / Real.log n) ^ n := by simp
    _ ≤ 2 ^ n * (48 * n / Real.log n) ^ n := by
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-! ### Lower bound -/

lemma aTot_ge_rate {n : ℕ} (hn : 1 ≤ n) (hL3 : 3 ≤ Real.log n) :
    (Real.exp (-2) * n / Real.log n) ^ n ≤ aTot n := by
  have hN0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.log n with hL
  have hL0 : 0 < L := by linarith
  have hNe : (n : ℝ) = Real.exp L := (Real.exp_log hN0).symm
  have hLN : L ≤ n := by rw [hNe]; have := Real.add_one_le_exp L; linarith
  set m := ⌈(n : ℝ) / L⌉₊ with hm
  have h1 : (n : ℝ) / L ≤ m := Nat.le_ceil _
  have h2 : (m : ℝ) < n / L + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (n : ℝ) / L ≤ n / 3 := by gcongr
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) h1
  have h4 : ((m : ℝ)) ^ (n - m) ≤ aTot n := by exact_mod_cast aTot_ge hmn
  refine le_trans ?_ h4
  have h5 : (m : ℝ) ^ m ≤ Real.exp (2 * n) := by
    calc (m : ℝ) ^ m ≤ (n : ℝ) ^ m := by gcongr
      _ = Real.exp (m * L) := by rw [Real.exp_nat_mul, ← hNe]
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : (m : ℝ) * L ≤ (n / L + 1) * L := by gcongr
        have e : ((n : ℝ) / L + 1) * L = n + L := by field_simp
        linarith
  have h6 : (Real.exp (-2) * n / L) ^ n = Real.exp (-(2 * n)) * (n / L) ^ n := by
    rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [h6]
  calc Real.exp (-(2 * n)) * (n / L) ^ n ≤ Real.exp (-(2 * n)) * (m : ℝ) ^ n := by gcongr
    _ = Real.exp (-(2 * n)) * ((m : ℝ) ^ m * (m : ℝ) ^ (n - m)) := by
        rw [← pow_add]; congr 2; omega
    _ ≤ Real.exp (-(2 * n)) * (Real.exp (2 * n) * (m : ℝ) ^ (n - m)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### The theorem -/

lemma eventually_big : ∀ᶠ n : ℕ in atTop, 3 ≤ Real.log n ∧
    64 * Real.log n ^ 3 ≤ Real.exp (Real.log n / 8) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ x : ℝ in atTop, x ^ 3 * Real.exp (-x) < 1 / 32768 :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually_lt_const (by norm_num)
  have h3 : Tendsto (fun n : ℕ => Real.log n / 8) atTop atTop := h1.atTop_div_const (by norm_num)
  filter_upwards [h1.eventually_ge_atTop 3, h3.eventually h2] with n hn hx
  refine ⟨hn, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hx
  have : (Real.log n / 8) ^ 3 = Real.log n ^ 3 / 512 := by ring
  rw [this] at hx
  linarith

/-- **Theorem 3.** There are constants `0 < c < C` such that the number `aTot n` of permutations of
`n` letters that avoid 13-24 lies between `(c n / log n)^n` and `(C n / log n)^n`, for all `n ≥ 2`. -/
theorem theorem_3 : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    (c * n / Real.log n) ^ n ≤ aTot n ∧ (aTot n : ℝ) ≤ (C * n / Real.log n) ^ n := by
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 eventually_big
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (Real.exp (-2)) (Real.log 2 / (n0 + 1)), max 96 (n0 : ℝ),
    lt_min (Real.exp_pos _) (by positivity), ?_, fun n hn => ?_⟩
  · refine lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le ?_ (le_max_left _ _))
    have : Real.exp (-2) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have hn1 : 1 ≤ n := by omega
  have hN0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hN2
  have hL0 : 0 < Real.log n := by linarith
  by_cases h : n0 ≤ n
  · obtain ⟨h1, h2⟩ := hn0 n h
    constructor
    · refine le_trans ?_ (aTot_ge_rate hn1 h1)
      have : 0 ≤ min (Real.exp (-2)) (Real.log 2 / (n0 + 1)) :=
        le_min (Real.exp_pos _).le (by positivity)
      gcongr
      exact min_le_left _ _
    · refine (aTot_le_rate hn1 h1 h2).trans ?_
      gcongr
      exact le_max_left _ _
  · have hlt : (n : ℝ) ≤ n0 := by exact_mod_cast (not_le.1 h).le
    constructor
    · have h1 : (1 : ℝ) ≤ aTot n := by
        have := aTot_ge (n := n) (m := 1) hn1
        rw [one_pow] at this
        exact_mod_cast this
      refine le_trans (pow_le_one₀ ?_ ?_) h1
      · have : 0 ≤ min (Real.exp (-2)) (Real.log 2 / (n0 + 1)) :=
          le_min (Real.exp_pos _).le (by positivity)
        positivity
      · rw [div_le_one hL0]
        calc min (Real.exp (-2)) (Real.log 2 / (n0 + 1)) * n
            ≤ Real.log 2 / (n0 + 1) * n := by gcongr; exact min_le_right _ _
          _ ≤ Real.log 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            gcongr; linarith
          _ ≤ _ := hL2
    · have h1 : (aTot n : ℝ) ≤ (n : ℝ) ^ n := by
        have h2 : aTot n ≤ Fintype.card (Equiv.Perm (Fin n)) := by
          classical
          unfold aTot; exact Finset.card_le_univ _
        rw [Fintype.card_perm, Fintype.card_fin] at h2
        exact_mod_cast h2.trans (Nat.factorial_le_pow n)
      refine h1.trans ?_
      gcongr
      rw [le_div_iff₀ hL0, mul_comm]
      gcongr
      refine le_trans ?_ (le_max_right _ _)
      have := Real.add_one_le_exp (Real.log n)
      rw [Real.exp_log hN0] at this
      linarith

end DS
