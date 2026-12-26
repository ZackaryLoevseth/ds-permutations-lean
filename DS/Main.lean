module

public import DS.Transfer
public import DS.Longest

@[expose] public section

open Filter Topology Polynomial

namespace DS

section
variable (K : Type*) [Field K]

/-- `F(x, q) = ∑_{n ≥ 1} ∑_k a(n,k) q^k x^n`, as a power series in `q` whose coefficients are power
series in `x`. -/
noncomputable def F : PowerSeries (PowerSeries K) :=
  PowerSeries.mk fun k => PowerSeries.mk fun n => if n = 0 then 0 else (a n k : K)

/-- `∂/∂x`, in every coefficient. -/
noncomputable def dx (G : PowerSeries (PowerSeries K)) : PowerSeries (PowerSeries K) :=
  PowerSeries.mk fun k => (PowerSeries.derivative (R := K)) (PowerSeries.coeff k G)

/-- `∂/∂q`. -/
noncomputable def dq (G : PowerSeries (PowerSeries K)) : PowerSeries (PowerSeries K) :=
  (PowerSeries.derivative (R := PowerSeries K)) G

/-- `∂_x^i ∂_q^j F`. -/
noncomputable def V (b : ℕ × ℕ) : PowerSeries (PowerSeries K) := (dx K)^[b.1] ((dq K)^[b.2] (F K))

/-- The coefficient of `q^k` of `F`, as a polynomial in `z = x / (1 - x)`. -/
noncomputable def fk (k : ℕ) : K[X] :=
  ∑ L ∈ Finset.Icc (k + 1) (lam (k + 1)), C (A (k + 1) L : K) * X ^ L

variable {K}

lemma dx_add (G H : PowerSeries (PowerSeries K)) : dx K (G + H) = dx K G + dx K H := by
  ext1 k; simp [dx]

lemma dx_mul_coe (c : K[X]) (G : PowerSeries (PowerSeries K)) :
    dx K (PowerSeries.C (c : PowerSeries K) * G) =
      PowerSeries.C ((derivative c : K[X]) : PowerSeries K) * G
        + PowerSeries.C (c : PowerSeries K) * dx K G := by
  ext1 k
  simp only [dx, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe]
  ring

lemma dx_X_mul (G : PowerSeries (PowerSeries K)) :
    dx K (PowerSeries.X * G) = PowerSeries.X * dx K G := by
  ext1 k
  cases k with
  | zero => simp [dx]
  | succ k => simp [dx, PowerSeries.coeff_succ_X_mul]

lemma dq_dx (G : PowerSeries (PowerSeries K)) : dq K (dx K G) = dx K (dq K G) := by
  ext1 k
  simp only [dq, dx, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  rw [Derivation.leibniz]
  have : (PowerSeries.derivative (R := K)) ((k : PowerSeries K) + 1) = 0 := by
    rw [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
  rw [this]
  simp [mul_comm]

lemma dq_dx_iterate (i : ℕ) (G : PowerSeries (PowerSeries K)) :
    dq K ((dx K)^[i] G) = (dx K)^[i] (dq K G) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dq_dx, ih]

/-- `x (1 - x) ∂_x`. -/
noncomputable def D1 (G : PowerSeries (PowerSeries K)) : PowerSeries (PowerSeries K) :=
  PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X) : PowerSeries K) * dx K G

/-- `q ∂_q`. -/
noncomputable def D2 (G : PowerSeries (PowerSeries K)) : PowerSeries (PowerSeries K) :=
  PowerSeries.X * dq K G

lemma coeff_D1 (G : PowerSeries (PowerSeries K)) (k : ℕ) :
    PowerSeries.coeff k (D1 G) = dd K (PowerSeries.coeff k G) := by
  rw [D1, PowerSeries.coeff_C_mul]
  simp [dx, dd]

lemma coeff_D2 (G : PowerSeries (PowerSeries K)) (k : ℕ) :
    PowerSeries.coeff k (D2 G) = (k : PowerSeries K) * PowerSeries.coeff k G := by
  cases k with
  | zero => simp [D2]
  | succ k =>
    rw [D2, PowerSeries.coeff_succ_X_mul, dq, PowerSeries.coeff_derivative]
    push_cast; ring

lemma coeff_D1_iterate (G : PowerSeries (PowerSeries K)) (i k : ℕ) :
    PowerSeries.coeff k (D1^[i] G) = (dd K)^[i] (PowerSeries.coeff k G) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_D1, ih]

lemma coeff_D2_iterate (G : PowerSeries (PowerSeries K)) (j k : ℕ) :
    PowerSeries.coeff k (D2^[j] G) = (k : PowerSeries K) ^ j * PowerSeries.coeff k G := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', coeff_D2, ih, pow_succ]; ring

lemma dd_natCast_pow_mul (k j : ℕ) (g : PowerSeries K) :
    dd K ((k : PowerSeries K) ^ j * g) = (k : PowerSeries K) ^ j * dd K g := by
  unfold dd
  rw [Derivation.leibniz]
  have : (PowerSeries.derivative (R := K)) ((k : PowerSeries K) ^ j) = 0 := by
    rw [← Nat.cast_pow, Derivation.map_natCast]
  rw [this]; simp only [smul_eq_mul]; ring

lemma dd_iterate_natCast_pow_mul (k j i : ℕ) (g : PowerSeries K) :
    (dd K)^[i] ((k : PowerSeries K) ^ j * g) = (k : PowerSeries K) ^ j * (dd K)^[i] g := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dd_natCast_pow_mul]

/-! ### The coefficients of `F` are polynomials in `z` -/

lemma zz_pow_succ (m : ℕ) : zz K ^ (m + 1) =
    PowerSeries.mk fun n => if n = 0 then 0 else ((n - 1).choose m : K) := by
  have h : geo K ^ (m + 1) = PowerSeries.mk fun n => ((m + n).choose m : K) := by
    have := PowerSeries.mk_one_pow_eq_mk_choose_add K m
    exact this
  ext n
  rw [zz, mul_pow, h, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with h1 h2 h2
  · omega
  · congr 2; omega
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

lemma sub_fk (k : ℕ) : sub K (fk K k) = PowerSeries.coeff k (F K) := by
  unfold fk F
  rw [map_sum, PowerSeries.coeff_mk]
  ext n
  rw [map_sum, PowerSeries.coeff_mk]
  have : ∀ L ∈ Finset.Icc (k + 1) (lam (k + 1)),
      PowerSeries.coeff n (sub K (C (A (k + 1) L : K) * X ^ L)) =
        if n = 0 then 0 else ((A (k + 1) L * (n - 1).choose (L - 1) : ℕ) : K) := by
    intro L hL
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := (Finset.mem_Icc.1 hL).1; omega⟩
    rw [map_mul, map_pow, sub_apply, sub_apply, Polynomial.aeval_X, Polynomial.aeval_C, zz_pow_succ,
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this]
  split_ifs with h
  · simp
  · rw [theorem_1 n k (by omega)]; push_cast; rfl

lemma natDegree_fk [CharZero K] (k : ℕ) : (fk K k).natDegree = lam (k + 1) := by
  have hle := le_lam (r := k + 1) (by omega)
  apply le_antisymm
  · refine natDegree_sum_le_of_forall_le _ _ fun L hL => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.1 hL).2
  · apply le_natDegree_of_ne_zero
    unfold fk
    rw [finsetSum_coeff, Finset.sum_eq_single (lam (k + 1))]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      exact_mod_cast (A_pos (by omega) hle le_rfl).ne'
    · intro L _ hL
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hL), mul_zero]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨hle, le_rfl⟩) h

lemma fk_ne_zero [CharZero K] (k : ℕ) : fk K k ≠ 0 := by
  intro h
  have h1 := natDegree_fk (K := K) k
  have h2 := le_lam (r := k + 1) (by omega)
  rw [h, natDegree_zero] at h1
  omega

lemma subq_Y (b : ℕ × ℕ) : subq K (Y (fk K) b) = D1^[b.1] (D2^[b.2] (F K)) := by
  ext1 k
  rw [coeff_D1_iterate, coeff_D2_iterate, dd_iterate_natCast_pow_mul, ← sub_fk, ← sub_Eop_iterate]
  simp [subq, Y]

/-! ### The operators are triangular combinations -/

/-- Mathlib finds a second (equal) module structure here; fix the one of the algebra. -/
noncomputable local instance (priority := 10000) : SMul (K[X])[X] (PowerSeries (PowerSeries K)) :=
  Algebra.toSMul

noncomputable local instance (priority := 10000) :
    Module (K[X])[X] (PowerSeries (PowerSeries K)) := Algebra.toModule

lemma dq_mul (G H : PowerSeries (PowerSeries K)) : dq K (G * H) = G * dq K H + H * dq K G := by
  letI : Algebra (PowerSeries K) (PowerSeries (PowerSeries K)) := MvPowerSeries.instAlgebra
  exact Derivation.leibniz (PowerSeries.derivative (R := PowerSeries K)) G H

/-- The span of `∂_x^i' ∂_q^j' F`, `i' ≤ i`, `j' ≤ j`, over `K[x][q]`. -/
noncomputable def Sp (K : Type*) [Field K] (i j : ℕ) : Submodule (K[X])[X] (PowerSeries (PowerSeries K)) :=
  Submodule.span _ (V K '' {b | b.1 ≤ i ∧ b.2 ≤ j})

lemma V_mem {i j : ℕ} {b : ℕ × ℕ} (h : b.1 ≤ i ∧ b.2 ≤ j) : V K b ∈ Sp K i j :=
  Submodule.subset_span ⟨b, h, rfl⟩

lemma Sp_mono {i j i' j' : ℕ} (h : i ≤ i') (h' : j ≤ j') : Sp K i j ≤ Sp K i' j' :=
  Submodule.span_mono (Set.image_mono fun _ hb => ⟨hb.1.trans h, hb.2.trans h'⟩)

lemma dx_smul_mem {i j : ℕ} (c : (K[X])[X]) (v : PowerSeries (PowerSeries K)) (hv : v ∈ Sp K i j)
    (hdv : dx K v ∈ Sp K (i + 1) j) : dx K (c • v) ∈ Sp K (i + 1) j := by
  have hv' := Sp_mono (Nat.le_succ i) le_rfl hv
  induction c using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, dx_add]; exact add_mem hp hq
  | monomial n c =>
    have hX : ∀ (n : ℕ) (w : PowerSeries (PowerSeries K)),
        dx K (PowerSeries.X ^ n * w) = PowerSeries.X ^ n * dx K w := by
      intro n w
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, dx_X_mul, ih, mul_assoc]
    have e : ∀ (p : K[X]) (w : PowerSeries (PowerSeries K)),
        (monomial n p : (K[X])[X]) • w = PowerSeries.X ^ n * (PowerSeries.C (p : PowerSeries K) * w) := by
      intro p w
      rw [Algebra.smul_def, ← C_mul_X_pow_eq_monomial]
      simp [PowerSeries.algebraMap_apply']
      ring
    rw [e, hX, dx_mul_coe, mul_add, ← e, ← e]
    exact add_mem (Submodule.smul_mem _ _ hv') (Submodule.smul_mem _ _ hdv)

lemma dx_mem {i j : ℕ} {v : PowerSeries (PowerSeries K)} (hv : v ∈ Sp K i j) :
    dx K v ∈ Sp K (i + 1) j := by
  have : v ∈ Sp K i j ∧ dx K v ∈ Sp K (i + 1) j := by
    unfold Sp at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, rfl⟩ := hv
      refine ⟨V_mem hb, ?_⟩
      have : dx K (V K b) = V K (b.1 + 1, b.2) := by simp [V, Function.iterate_succ_apply']
      rw [this]
      exact V_mem ⟨Nat.succ_le_succ hb.1, hb.2⟩
    | zero =>
      refine ⟨zero_mem _, ?_⟩
      have : dx K (0 : PowerSeries (PowerSeries K)) = 0 := by ext1 k; simp [dx]
      rw [this]; exact zero_mem _
    | add v w _ _ hv hw => exact ⟨add_mem hv.1 hw.1, by rw [dx_add]; exact add_mem hv.2 hw.2⟩
    | smul c v _ hv => exact ⟨Submodule.smul_mem _ _ hv.1, dx_smul_mem c v hv.1 hv.2⟩
  exact this.2

lemma D1_mem {i j : ℕ} {v : PowerSeries (PowerSeries K)} (hv : v ∈ Sp K i j) :
    D1 v ∈ Sp K (i + 1) j := by
  have : D1 v = (C (X * (1 - X)) : (K[X])[X]) • dx K v := by
    rw [Algebra.smul_def, D1]
    congr 1
    simp [PowerSeries.algebraMap_apply']
  rw [this]
  exact Submodule.smul_mem _ _ (dx_mem hv)

lemma dq_smul_mem {i j : ℕ} (c : (K[X])[X]) (v : PowerSeries (PowerSeries K)) (hv : v ∈ Sp K i j)
    (hdv : dq K v ∈ Sp K i (j + 1)) : dq K (c • v) ∈ Sp K i (j + 1) := by
  have hv' := Sp_mono le_rfl (Nat.le_succ j) hv
  have e : dq K (c • v) = (derivative c) • v + c • dq K v := by
    have h1 : (algebraMap (K[X])[X] (PowerSeries (PowerSeries K))) c =
        ((c.map (Polynomial.coeToPowerSeries.ringHom (R := K)) : (PowerSeries K)[X]) :
          PowerSeries (PowerSeries K)) := by
      ext1 m; simp [PowerSeries.algebraMap_apply']
    have h2 : (algebraMap (K[X])[X] (PowerSeries (PowerSeries K))) (derivative c) =
        ((derivative (c.map (Polynomial.coeToPowerSeries.ringHom (R := K))) : (PowerSeries K)[X]) :
          PowerSeries (PowerSeries K)) := by
      rw [derivative_map]; ext1 m; simp [PowerSeries.algebraMap_apply']
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, h1, h2, dq_mul]
    have h3 : dq K ((c.map (Polynomial.coeToPowerSeries.ringHom (R := K)) : (PowerSeries K)[X]) :
          PowerSeries (PowerSeries K)) = ((derivative
            (c.map (Polynomial.coeToPowerSeries.ringHom (R := K))) : (PowerSeries K)[X]) :
          PowerSeries (PowerSeries K)) := PowerSeries.derivative_coe _
    rw [h3]
    ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hv') (Submodule.smul_mem _ _ hdv)

lemma dq_mem {i j : ℕ} {v : PowerSeries (PowerSeries K)} (hv : v ∈ Sp K i j) :
    dq K v ∈ Sp K i (j + 1) := by
  have : v ∈ Sp K i j ∧ dq K v ∈ Sp K i (j + 1) := by
    unfold Sp at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, rfl⟩ := hv
      refine ⟨V_mem hb, ?_⟩
      have : dq K (V K b) = V K (b.1, b.2 + 1) := by
        simp [V, dq_dx_iterate, Function.iterate_succ_apply']
      rw [this]
      exact V_mem ⟨hb.1, Nat.succ_le_succ hb.2⟩
    | zero => exact ⟨zero_mem _, by rw [dq, map_zero]; exact zero_mem _⟩
    | add v w _ _ hv hw =>
      exact ⟨add_mem hv.1 hw.1, by rw [dq, map_add]; exact add_mem hv.2 hw.2⟩
    | smul c v _ hv => exact ⟨Submodule.smul_mem _ _ hv.1, dq_smul_mem c v hv.1 hv.2⟩
  exact this.2

lemma D2_iterate_mem (j : ℕ) : D2^[j] (F K) ∈ Sp K 0 j := by
  induction j with
  | zero => exact V_mem (b := (0, 0)) ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have : D2 (D2^[j] (F K)) = (X : (K[X])[X]) • dq K (D2^[j] (F K)) := by
      rw [Algebra.smul_def, D2]
      congr 1
      simp [PowerSeries.algebraMap_apply']
    rw [this]
    exact Submodule.smul_mem _ _ (dq_mem ih)

lemma W_mem (i j : ℕ) : D1^[i] (D2^[j] (F K)) ∈ Sp K i j := by
  induction i with
  | zero => exact D2_iterate_mem j
  | succ i ih => rw [Function.iterate_succ_apply']; exact D1_mem ih

/-! ### Theorem 2(a) -/

/-- **Theorem 2(a)**, from the two classical facts about `λ₃` that the paper quotes: it grows
faster than linearly and it is at most `r^(1+o(1))`. All mixed derivatives `∂_x^i ∂_q^j F` are
algebraically independent over `K[x][q]`. -/
theorem theorem_2a_of_growth [CharZero K]
    (hlow : Tendsto (fun r : ℕ => (lam r : ℝ) / r) atTop atTop)
    (hupp : ∀ t : ℕ, Tendsto (fun r : ℕ => ((lam r : ℝ) / r) ^ t / r) atTop (𝓝 0)) :
    AlgebraicIndependent (K[X])[X] (V K) := by
  classical
  have h1 : Tendsto (fun k => ((fk K k).natDegree : ℝ) / k) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hlow.comp (tendsto_add_atTop_nat 1))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Function.comp_apply, natDegree_fk]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk0
    push_cast; linarith
  have h2 : ∀ t : ℕ, Tendsto (fun k => (((fk K k).natDegree : ℝ) / k) ^ t / k) atTop (𝓝 0) := by
    intro t
    have h3 := ((hupp t).comp (tendsto_add_atTop_nat 1)).const_mul ((2 : ℝ) ^ (t + 1))
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h3
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    simp only [Function.comp_apply, natDegree_fk]
    have g1 : (1 : ℝ) / k ≤ 2 * (1 / ((k + 1 : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hk0 (by positivity)]; push_cast; linarith
    have g2 : (lam (k + 1) : ℝ) / k ≤ 2 * ((lam (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg (α := ℝ) (lam (k + 1)))
      calc (lam (k + 1) : ℝ) / k = lam (k + 1) * (1 / k) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc ((lam (k + 1) : ℝ) / k) ^ t / k = ((lam (k + 1) : ℝ) / k) ^ t * (1 / k) := by ring
      _ ≤ (2 * ((lam (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ t * (2 * (1 / ((k + 1 : ℕ) : ℝ))) := by
        gcongr
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have hW := transfer K _ (crit (fk K) fk_ne_zero h1 h2)
  rw [algebraicIndependent_iff]
  intro P hP
  obtain ⟨n, g, hg, Q, rfl⟩ := MvPolynomial.exists_fin_rename P
  rw [MvPolynomial.aeval_rename] at hP
  -- all indices lie in a box
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, (g i).1 ≤ m ∧ (g i).2 ≤ m :=
    ⟨Finset.univ.sup fun i => max (g i).1 (g i).2, fun i =>
      ⟨(le_max_left _ _).trans (Finset.le_sup (f := fun i => max (g i).1 (g i).2) (Finset.mem_univ i)),
       (le_max_right _ _).trans
        (Finset.le_sup (f := fun i => max (g i).1 (g i).2) (Finset.mem_univ i))⟩⟩
  let e : Fin (m + 1) × Fin (m + 1) → ℕ × ℕ := fun b => (b.1, b.2)
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hWe := hW.comp e he
  have hspan : ∀ b : Fin (m + 1) × Fin (m + 1), ∃ c : Fin (m + 1) × Fin (m + 1) → (K[X])[X],
      ∑ b', c b' • V K (e b') = subq K (Y (fk K) (e b)) := by
    intro b
    rw [← Submodule.mem_span_range_iff_exists_fun, subq_Y]
    have h3 := Sp_mono (K := K) (Nat.lt_succ_iff.1 b.1.2) (Nat.lt_succ_iff.1 b.2.2) (W_mem b.1 b.2)
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨b', hb', rfl⟩
    exact ⟨(⟨b'.1, Nat.lt_succ_iff.2 hb'.1⟩, ⟨b'.2, Nat.lt_succ_iff.2 hb'.2⟩), rfl⟩
  choose N hN using hspan
  haveI : IsDomain (PowerSeries (PowerSeries K)) := NoZeroDivisors.to_isDomain _
  have hV := algInd_of_linear _ (fun b => V K (e b)) (Matrix.of N) hWe (fun b => by
    simp only [Function.comp_apply, Matrix.of_apply, ← Algebra.smul_def]
    exact (hN b).symm)
  -- the given variables are among them
  let g' : Fin n → Fin (m + 1) × Fin (m + 1) := fun i =>
    (⟨(g i).1, Nat.lt_succ_iff.2 (hm i).1⟩, ⟨(g i).2, Nat.lt_succ_iff.2 (hm i).2⟩)
  have hg' : Function.Injective g' := by
    intro i j h
    simp only [g', Prod.mk.injEq, Fin.mk.injEq] at h
    exact hg (Prod.ext h.1 h.2)
  have h4 := (algebraicIndependent_iff.1 (hV.comp g' hg')) Q hP
  rw [h4, map_zero]

end
end DS
