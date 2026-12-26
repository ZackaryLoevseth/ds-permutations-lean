module

public import DS.Lower
public import DS.Main

@[expose] public section

open Filter Topology

namespace DS

/-! ### `λ₃` grows faster than linearly -/

lemma lam_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : lam m + lam n ≤ lam (m + n) := by
  obtain ⟨u, hu⟩ := exists_ds_lam hm
  obtain ⟨v, hv⟩ := exists_ds_lam hn
  set M := lam m with hM
  have hne : ∀ (a : Fin m) (b : Fin n), Fin.castAdd n a ≠ Fin.natAdd m b := by
    intro a b h
    have := congrArg Fin.val h
    simp at this; omega
  have : IsDS (fun i => if i < M then Fin.castAdd n (u i) else Fin.natAdd m (v (i - M)))
      (M + lam n) := by
    refine ⟨fun i hi => ?_, fun a b c d e h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    · simp only
      split_ifs with g1 g2 g2
      · intro h; exact hu.1 i g2 (Fin.castAdd_injective _ _ h)
      · exact hne _ _
      · omega
      · intro h
        have h' := (Fin.natAdd_injective _ _) h
        have e : i + 1 - M = i - M + 1 := by omega
        rw [e] at h'
        exact hv.1 (i - M) (by omega) h'
    · simp only at h6 h7 h8 ⊢
      by_cases ge : e < M
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)] at h6 h7 h8
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [hu.2 a b c d e h1 h2 h3 h4 ge (Fin.castAdd_injective _ _ h6)
          (Fin.castAdd_injective _ _ h7) (Fin.castAdd_injective _ _ h8)]
      · by_cases ga : a < M
        · exfalso
          rw [ite_eq_right ge] at h7
          rw [ite_eq_left ga] at h6
          rw [← h6] at h7
          exact hne _ _ h7
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h6 h7 h8
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hv.2 (a - M) (b - M) (c - M) (d - M) (e - M) (by omega) (by omega) (by omega)
            (by omega) (by omega) (Fin.natAdd_injective _ _ h6) (Fin.natAdd_injective _ _ h7)
            (Fin.natAdd_injective _ _ h8)]
  exact this.le_lam

lemma lam_mul {r : ℕ} (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q) : q * lam r ≤ lam (q * r) := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have := lam_add (m := q * r) (n := r) (Nat.mul_pos hq hr) hr
    rw [add_mul, add_mul, one_mul, one_mul]; omega

/-- `λ₃(r) / r → ∞`. -/
theorem lam_superlinear : Tendsto (fun r : ℕ => (lam r : ℝ) / r) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * C)
  obtain ⟨r₀, hr₀, h0⟩ := Low.exists_ratio (k + 1) (by omega)
  have h1 : k * r₀ ≤ lam r₀ := by rw [add_mul, one_mul] at h0; omega
  filter_upwards [eventually_ge_atTop (r₀ + 1)] with r hr
  -- write `r = q r₀ + s`
  set q := r / r₀ with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff hr₀).2 (by omega)
  have hdiv := Nat.div_add_mod r r₀
  have hmod := Nat.mod_lt r hr₀
  have h2 : q * lam r₀ ≤ lam r := by
    refine (lam_mul hr₀ q hq1).trans ?_
    rcases Nat.eq_zero_or_pos (r % r₀) with h | h
    · have : q * r₀ = r := by rw [mul_comm, hq]; omega
      rw [this]
    · have h3 := lam_add (m := q * r₀) (n := r % r₀) (Nat.mul_pos hq1 hr₀) h
      have : q * r₀ + r % r₀ = r := by rw [mul_comm, hq]; omega
      rw [this] at h3; omega
  have h4 : k * r ≤ 2 * lam r := by
    have g1 : r ≤ 2 * (q * r₀) := by
      have : r₀ * 1 ≤ r₀ * q := Nat.mul_le_mul_left _ hq1
      rw [mul_comm q r₀]; rw [← hq] at hdiv; omega
    calc k * r ≤ k * (2 * (q * r₀)) := Nat.mul_le_mul_left _ g1
      _ = 2 * (q * (k * r₀)) := by ring
      _ ≤ 2 * (q * lam r₀) := by gcongr
      _ ≤ 2 * lam r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ hr0]
  have h5 : (k : ℝ) * r ≤ 2 * lam r := by exact_mod_cast h4
  have h6 := mul_le_mul_of_nonneg_right hk hr0.le
  linarith

/-! ### `λ₃(r) = O(r log r)` -/

lemma lam_succ_le {n : ℕ} (hn : 1 ≤ n) : n * lam (n + 1) ≤ (n + 1) * (lam n + 2) := by
  classical
  obtain ⟨u, hu⟩ := exists_ds_lam (r := n + 1) (by omega)
  set M := lam (n + 1) with hM
  -- the least frequent letter
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
    (fun x => ((Finset.range M).filter fun i => u i = x).card) ⟨0, Finset.mem_univ _⟩
  set c := ((Finset.range M).filter fun i => u i = x).card with hc
  have hcM : (n + 1) * c ≤ M := by
    have h1 : M = ∑ y : Fin (n + 1), ((Finset.range M).filter fun i => u i = y).card := by
      have := Finset.card_eq_sum_card_fiberwise (s := Finset.range M) (f := u)
        (t := (Finset.univ : Finset (Fin (n + 1)))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rwa [Finset.card_range] at this
    calc (n + 1) * c = ∑ _y : Fin (n + 1), c := by simp
      _ ≤ _ := Finset.sum_le_sum fun y _ => hx y (Finset.mem_univ y)
      _ = M := h1.symm
  set T := (Finset.range M).filter fun i => 2 ≤ i ∧ u i ≠ x ∧ u (i - 1) = x ∧ u (i - 2) = u i with hT
  have hTc : T.card ≤ 2 := by
    by_contra hcon
    rw [not_le, Finset.two_lt_card_iff] at hcon
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := hcon
    have main : ∀ i j k, i < j → j < k → i ∈ T → j ∈ T → k ∈ T → False := by
      intro i j k h1 h2 hi hj hk
      simp only [hT, Finset.mem_filter, Finset.mem_range] at hi hj hk
      have n1 : i ≠ j - 1 := by intro h; rw [← h] at hj; exact hi.2.2.1 hj.2.2.2.1
      have n2 : j ≠ k - 1 := by intro h; rw [← h] at hk; exact hj.2.2.1 hk.2.2.2.1
      have := hu.2 (i - 1) (j - 2) (j - 1) j (k - 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by rw [hi.2.2.2.1, hj.2.2.2.1]) (by rw [hj.2.2.2.1, hk.2.2.2.1]) hj.2.2.2.2
      rw [hi.2.2.2.1, hj.2.2.2.2] at this
      exact hj.2.2.1 this.symm
    rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hik with b | b <;>
      rcases lt_or_gt_of_ne hjk with c | c
    · exact main _ _ _ a c hi hj hk
    · exact main _ _ _ b c hi hk hj
    · exact absurd (a.trans c) (not_lt.2 b.le)
    · exact main _ _ _ b a hk hi hj
    · exact main _ _ _ a b hj hi hk
    · exact absurd (b.trans c) (not_lt.2 a.le)
    · exact main _ _ _ c b hj hk hi
    · exact main _ _ _ c a hk hj hi
  set Kp := (Finset.range M).filter fun i => u i ≠ x ∧ i ∉ T with hKp
  have hcount : M ≤ Kp.card + c + 2 := by
    have h1 : Finset.range M ⊆ (Kp ∪ (Finset.range M).filter fun i => u i = x) ∪ T := by
      intro i hi
      simp only [Finset.mem_union, hKp, Finset.mem_filter, hi, true_and]
      tauto
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le Kp ((Finset.range M).filter fun i => u i = x)
    rw [Finset.card_range] at h2
    omega
  -- the kept places form a sequence over `n` letters
  let g : Fin (n + 1) → Fin n := fun y =>
    if h : y ≠ x then (finSuccAboveEquiv x).symm ⟨y, h⟩ else ⟨0, hn⟩
  have hg : ∀ y z, y ≠ x → z ≠ x → g y = g z → y = z := by
    intro y z hy hz h
    simp only [g, hy, hz, ne_eq, not_false_eq_true, dif_pos] at h
    have := (finSuccAboveEquiv x).symm.injective h
    simpa using this
  let e := Kp.orderEmbOfFin rfl
  have heK : ∀ i, e i ∈ Kp := fun i => Kp.orderEmbOfFin_mem rfl i
  have heM : ∀ i, e i < M := fun i => by
    have := heK i; simp only [hKp, Finset.mem_filter, Finset.mem_range] at this; exact this.1
  have hex : ∀ i, u (e i) ≠ x := fun i => by
    have := heK i; simp only [hKp, Finset.mem_filter, Finset.mem_range] at this; exact this.2.1
  have hbetween : ∀ (m : ℕ) (hm : m + 1 < Kp.card) (j : ℕ), e ⟨m, by omega⟩ < j →
      j < e ⟨m + 1, hm⟩ → j ∉ Kp := by
    intro m hm j h1 h2 hj
    have : j ∈ Set.range e := by
      have := Kp.range_orderEmbOfFin rfl
      rw [this]; exact hj
    obtain ⟨l, rfl⟩ := this
    have h3 := e.lt_iff_lt.1 h1
    have h4 := e.lt_iff_lt.1 h2
    rw [Fin.lt_def] at h3 h4
    simp only at h3 h4; omega
  let v : ℕ → Fin n := fun m => if h : m < Kp.card then g (u (e ⟨m, h⟩)) else ⟨0, hn⟩
  have hv' : ∀ m (h : m < Kp.card), v m = g (u (e ⟨m, h⟩)) := fun m h => by simp [v, h]
  have hvinj : ∀ m m' (h : m < Kp.card) (h' : m' < Kp.card), v m = v m' →
      u (e ⟨m, h⟩) = u (e ⟨m', h'⟩) := by
    intro m m' h h' hmm
    rw [hv' m h, hv' m' h'] at hmm
    exact hg _ _ (hex _) (hex _) hmm
  have hvDS : IsDS v Kp.card := by
    refine ⟨fun m hm hmm => ?_, fun a b c d f h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    · have huu := hvinj m (m + 1) (by omega) hm hmm
      set i := e ⟨m, by omega⟩ with hi
      set i' := e ⟨m + 1, hm⟩ with hi'
      have hii : i < i' := e.lt_iff_lt.2 (Fin.lt_def.2 (Nat.lt_succ_self m))
      have hi'M : i' < M := heM _
      have hix : u i ≠ x := hex _
      have claim : ∀ j, i ≤ j → j < i' → u j = x ∨ u j = u i := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro h1 h2
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · right; rw [h]
          · have hjK := hbetween m hm j h h2
            simp only [hKp, hT, Finset.mem_filter, Finset.mem_range] at hjK
            by_cases hjx : u j = x
            · exact Or.inl hjx
            · have hj2 : 2 ≤ j ∧ u (j - 1) = x ∧ u (j - 2) = u j := by
                by_contra hcon
                apply hjK
                refine ⟨by omega, hjx, fun h => hcon ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
              have h3 : i ≠ j - 1 := by intro h; rw [← h] at hj2; exact hix hj2.2.1
              rw [← hj2.2.2]
              exact ih (j - 2) (by omega) (by omega) (by omega)
      have hadj := hu.1 (i' - 1) (by omega)
      have e1 : i' - 1 + 1 = i' := by omega
      rw [e1] at hadj
      have hne1 : i ≠ i' - 1 := by intro h; rw [← h] at hadj; exact hadj huu
      have h3 : u (i' - 1) = x := by
        rcases claim (i' - 1) (by omega) (by omega) with h | h
        · exact h
        · rw [huu] at h; exact absurd h hadj
      have hadj2 := hu.1 (i' - 2) (by omega)
      have e2 : i' - 2 + 1 = i' - 1 := by omega
      rw [e2, h3] at hadj2
      have h4 : u (i' - 2) = u i' := by
        rcases claim (i' - 2) (by omega) (by omega) with h | h
        · exact absurd h hadj2
        · rw [h, huu]
      have hK := heK ⟨m + 1, hm⟩
      rw [← hi'] at hK
      simp only [hKp, hT, Finset.mem_filter, Finset.mem_range] at hK
      exact hK.2.2 ⟨hi'M, by omega, hK.2.1, h3, h4⟩
    · have := hu.2 (e ⟨a, by omega⟩) (e ⟨b, by omega⟩) (e ⟨c, by omega⟩) (e ⟨d, by omega⟩) (e ⟨f, h5⟩)
        (e.lt_iff_lt.2 (Fin.lt_def.2 h1)) (e.lt_iff_lt.2 (Fin.lt_def.2 h2))
        (e.lt_iff_lt.2 (Fin.lt_def.2 h3)) (e.lt_iff_lt.2 (Fin.lt_def.2 h4)) (heM _)
        (hvinj _ _ _ _ h6) (hvinj _ _ _ _ h7) (hvinj _ _ _ _ h8)
      rw [hv' a (by omega), hv' b (by omega), this]
  have hK := hvDS.le_lam
  have h1 : M ≤ lam n + c + 2 := by omega
  have h2 : (n + 1) * M ≤ (n + 1) * (lam n + 2) + M := by
    calc (n + 1) * M ≤ (n + 1) * (lam n + c + 2) := Nat.mul_le_mul_left _ h1
      _ = (n + 1) * (lam n + 2) + (n + 1) * c := by ring
      _ ≤ _ := by omega
  have h3 : (n + 1) * M = n * M + M := by ring
  omega

lemma lam_div_le (n : ℕ) (hn : 1 ≤ n) : (lam n : ℝ) / n ≤ lam 1 + 4 * Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) * lam (n + 1) ≤ (n + 1) * (lam n + 2) := by exact_mod_cast lam_succ_le hn
    have h2 : (lam (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (lam n : ℝ) / n + 2 / n := by
      rw [← add_div, div_le_div_iff₀ (by positivity) hn0]
      push_cast; linarith
    have h3 : (2 : ℝ) / n ≤ 4 * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) := by
      rw [← Real.log_div (by positivity) hn0.ne']
      have h4 := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
      have h5 : 1 - (((n + 1 : ℕ) : ℝ) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
        push_cast; field_simp; ring
      rw [h5] at h4
      have h6 : (2 : ℝ) / n ≤ 4 * (1 / ((n : ℝ) + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hn0 (by positivity)]; linarith
      linarith
    linarith

theorem lam_upper (t : ℕ) : Tendsto (fun r : ℕ => ((lam r : ℝ) / r) ^ t / r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ t / x) atTop (𝓝 0) := by
    have := (Real.isLittleO_pow_log_id_atTop (n := t)).tendsto_div_nhds_zero
    simpa using this
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul ((8 : ℝ) ^ t)
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h2
  have h3 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (lam 1 : ℝ)
  filter_upwards [h3, eventually_ge_atTop 1] with r hr hr1
  simp only [Function.comp_apply] at hr ⊢
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have h4 := lam_div_le r hr1
  have h5 : (0 : ℝ) ≤ lam 1 := Nat.cast_nonneg _
  have h6 : (lam r : ℝ) / r ≤ 8 * Real.log r := by linarith
  calc ((lam r : ℝ) / r) ^ t / r ≤ (8 * Real.log r) ^ t / r := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **Theorem 2(a)**, with nothing assumed: over any field `K` of characteristic zero the mixed
derivatives `∂_x^i ∂_q^j F`, `i, j ≥ 0`, are algebraically independent over `K[x][q]`. -/
theorem theorem_2a (K : Type*) [Field K] [CharZero K] :
    AlgebraicIndependent (Polynomial (Polynomial K)) (V K) :=
  theorem_2a_of_growth lam_superlinear lam_upper

end DS
