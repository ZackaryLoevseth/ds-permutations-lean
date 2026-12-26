module

public import DS.Nonvanish

@[expose] public section

open Filter Topology Polynomial

namespace DS

/-! ### Taylor expansion modulo a square -/

lemma taylor_dvd {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]
    (x : S) (y δ : ι → S) (hδ : ∀ i, x ∣ δ i) (P : MvPolynomial ι R) :
    x * x ∣ MvPolynomial.aeval (fun i => y i - δ i) P - MvPolynomial.aeval y P
      + ∑ i, MvPolynomial.aeval y (MvPolynomial.pderiv i P) * δ i := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := dvd_add hp hq
    convert this using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p n hp =>
    set A := MvPolynomial.aeval (fun i => y i - δ i) p
    set B := MvPolynomial.aeval y p
    set D := ∑ i, MvPolynomial.aeval y (MvPolynomial.pderiv i p) * δ i with hD
    have hDx : x ∣ D := Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (hδ i) _
    have hAB : x ∣ A - B := by
      have h1 : x ∣ A - B + D := (Dvd.intro _ rfl).trans hp
      have := dvd_sub h1 hDx
      simpa using this
    have e : ∑ i, MvPolynomial.aeval y (MvPolynomial.pderiv i (p * MvPolynomial.X n)) * δ i
        = D * y n + B * δ n := by
      have : ∀ i, MvPolynomial.aeval y (MvPolynomial.pderiv i (p * MvPolynomial.X n)) * δ i
          = MvPolynomial.aeval y (MvPolynomial.pderiv i p) * δ i * y n
            + (if i = n then B * δ n else 0) := by
        intro i
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
        by_cases h : i = n
        · subst h; simp [B]; ring
        · simp [h, Pi.single_apply, Ne.symm h]; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ n]
      simp [hD]
    rw [e, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have : A * (y n - δ n) - B * y n + (D * y n + B * δ n) =
        (A - B + D) * y n - (A - B) * δ n := by ring
    rw [this]
    exact dvd_sub (Dvd.dvd.mul_right hp _) (mul_dvd_mul hAB (hδ n))

lemma totalDegree_pderiv_lt {R ι : Type*} [CommRing R] (P : MvPolynomial ι R) (i : ι)
    (h : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  classical
  have key : ∀ m ∈ (MvPolynomial.pderiv i P).support, (m.sum fun _ e => e) < P.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have h1 : m + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      simp [h0]
    have := MvPolynomial.le_totalDegree h1
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
    omega
  obtain ⟨m, hm⟩ := (MvPolynomial.support_nonempty (p := MvPolynomial.pderiv i P)).2 h
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff]
  · exact key
  · exact lt_of_le_of_lt (Nat.zero_le _) (key m hm)

/-- In characteristic zero a polynomial all of whose partial derivatives vanish is constant. -/
lemma eq_C_of_pderiv_eq_zero {R ι : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (P : MvPolynomial ι R) (h : ∀ i, MvPolynomial.pderiv i P = 0) :
    P = MvPolynomial.C (P.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (Finsupp.ext fun i => (hc i).symm)
    have h1 : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    have h2 : (MvPolynomial.pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; simp
    rw [MvPolynomial.coeff_pderiv, ← h1] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exfalso
      have : (((m - Finsupp.single i 1 : ι →₀ ℕ) i + 1 : ℕ) : R) = 0 := by exact_mod_cast h3
      exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 this)

/-! ### Degrees of the coefficients of a polynomial in truncated series -/

/-- The coefficient of `q^m`, `m ≤ N + h`, has degree at most `B + R * (min m (N-1) - (h+1))`. -/
def Filt {K : Type*} [Field K] (B R : ℝ) (N h : ℕ) (A : PowerSeries K[X]) : Prop :=
  ∀ m ≤ N + h, ((PowerSeries.coeff m A).natDegree : ℝ) ≤ B + R * ((min m (N - 1) - (h + 1) : ℕ) : ℝ)

section
variable {K : Type*} [Field K] {B B' R : ℝ} {N h : ℕ} {A A' : PowerSeries K[X]}

lemma Filt.mono (hB : B ≤ B') (hA : Filt B R N h A) : Filt B' R N h A := fun m hm =>
  (hA m hm).trans (by linarith)

lemma Filt.add (hA : Filt B R N h A) (hA' : Filt B R N h A') : Filt B R N h (A + A') := by
  intro m hm
  rw [map_add]
  have := natDegree_add_le (PowerSeries.coeff m A) (PowerSeries.coeff m A')
  have h2 : ((PowerSeries.coeff m A + PowerSeries.coeff m A').natDegree : ℝ) ≤
      max ((PowerSeries.coeff m A).natDegree : ℝ) ((PowerSeries.coeff m A').natDegree : ℝ) := by
    exact_mod_cast this
  exact h2.trans (max_le (hA m hm) (hA' m hm))

lemma Filt.mul (hB : 0 ≤ B) (hB' : 0 ≤ B') (hR : 0 ≤ R)
    (hA : Filt B R N h A) (hA' : Filt B' R N h A') : Filt (B + B') R N h (A * A') := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  have h0 : 0 ≤ B + B' + R * ((min m (N - 1) - (h + 1) : ℕ) : ℝ) := by positivity
  refine (Nat.le_floor_iff h0).1 (natDegree_sum_le_of_forall_le _ _ fun x hx => ?_)
  rw [Finset.mem_antidiagonal] at hx
  refine natDegree_mul_le.trans ((Nat.le_floor_iff h0).2 ?_)
  have h1 := hA x.1 (by omega)
  have h2 := hA' x.2 (by omega)
  have h3 : (((min x.1 (N - 1) - (h + 1) : ℕ) : ℝ) + ((min x.2 (N - 1) - (h + 1) : ℕ) : ℝ)) ≤
      ((min m (N - 1) - (h + 1) : ℕ) : ℝ) := by
    have : (min x.1 (N - 1) - (h + 1)) + (min x.2 (N - 1) - (h + 1)) ≤ min m (N - 1) - (h + 1) := by
      omega
    exact_mod_cast this
  have h4 := mul_le_mul_of_nonneg_left h3 hR
  push_cast at h1 h2 h4 ⊢
  linarith
end

lemma filt_aeval {K ι : Type*} [Field K] {B : ℝ} (hB : 0 ≤ B) (P : MvPolynomial ι (K[X])[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (N h : ℕ) (A : ι → PowerSeries K[X]), 0 ≤ R →
      (∀ i, Filt B R N h (A i)) → Filt C R N h (MvPolynomial.aeval A P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨((a.support.sup fun m => (a.coeff m).natDegree : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
    intro R N h A hR _ m _
    rw [MvPolynomial.aeval_C]
    have e : PowerSeries.coeff m (algebraMap (K[X])[X] (PowerSeries K[X]) a) = a.coeff m := by
      simp [PowerSeries.algebraMap_apply']
    rw [e]
    have h1 : (a.coeff m).natDegree ≤ a.support.sup fun m => (a.coeff m).natDegree := by
      by_cases hm : a.coeff m = 0
      · simp [hm]
      · exact Finset.le_sup (f := fun m => (a.coeff m).natDegree) (mem_support_iff.2 hm)
    have h2 : ((a.coeff m).natDegree : ℝ) ≤ ((a.support.sup fun m => (a.coeff m).natDegree : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact h2.trans (le_add_of_nonneg_right (by positivity))
  | add p q hp hq =>
    obtain ⟨C, hC, h1⟩ := hp
    obtain ⟨C', hC', h2⟩ := hq
    refine ⟨max C C', hC.trans (le_max_left _ _), fun R N h A hR hA => ?_⟩
    rw [map_add]
    exact ((h1 R N h A hR hA).mono (le_max_left _ _)).add ((h2 R N h A hR hA).mono (le_max_right _ _))
  | mul_X p n hp =>
    obtain ⟨C, hC, h1⟩ := hp
    refine ⟨C + B, by positivity, fun R N h A hR hA => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    exact (h1 R N h A hR hA).mul hC hB hR (hA n)

/-! ### The operators -/

/-- `z d/dz` on polynomials. -/
noncomputable def Eop {K : Type*} [Field K] (p : K[X]) : K[X] := X * derivative p

lemma coeff_Eop {K : Type*} [Field K] (p : K[X]) (n : ℕ) : (Eop p).coeff n = n * p.coeff n := by
  cases n with
  | zero => simp [Eop]
  | succ n => rw [Eop, coeff_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_Eop_iterate {K : Type*} [Field K] (p : K[X]) (i n : ℕ) :
    (Eop^[i] p).coeff n = (n : K) ^ i * p.coeff n := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', coeff_Eop, ih]; ring

lemma natDegree_Eop_iterate_le {K : Type*} [Field K] (p : K[X]) (i : ℕ) :
    (Eop^[i] p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_Eop_iterate, coeff_eq_zero_of_natDegree_lt hn, mul_zero]

/-- `(z ∂_z)^i (q ∂_q)^j` applied to `∑ f_k(z) q^k`. -/
noncomputable def Y {K : Type*} [Field K] (f : ℕ → K[X]) (a : ℕ × ℕ) : PowerSeries K[X] :=
  PowerSeries.mk fun k => (k : K[X]) ^ a.2 * Eop^[a.1] (f k)

lemma natDegree_coeff_Y_le {K : Type*} [Field K] (f : ℕ → K[X]) (a : ℕ × ℕ) (k : ℕ) :
    (PowerSeries.coeff k (Y f a)).natDegree ≤ (f k).natDegree := by
  rw [Y, PowerSeries.coeff_mk]
  refine natDegree_mul_le.trans ?_
  have h1 : ((k : K[X]) ^ a.2).natDegree = 0 := by
    rw [← Nat.cast_pow]; exact natDegree_natCast _
  rw [h1, zero_add]
  exact natDegree_Eop_iterate_le _ _

lemma coeff_coeff_Y {K : Type*} [Field K] (f : ℕ → K[X]) (a : ℕ × ℕ) (k n : ℕ) :
    (PowerSeries.coeff k (Y f a)).coeff n = (k : K) ^ a.2 * ((n : K) ^ a.1 * (f k).coeff n) := by
  rw [Y, PowerSeries.coeff_mk, ← Nat.cast_pow, ← C_eq_natCast, coeff_C_mul, coeff_Eop_iterate]
  push_cast; rfl

/-! ### The criterion -/

/-- Proposition 7 of the paper for a finite set of derivatives. -/
theorem crit_finite {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
    (e : ι → ℕ × ℕ) (he : Function.Injective e) (f : ℕ → K[X]) (hf : ∀ k, f k ≠ 0)
    (h1 : Tendsto (fun k => ((f k).natDegree : ℝ) / k) atTop atTop)
    (h2 : ∀ t : ℕ, Tendsto (fun k => (((f k).natDegree : ℝ) / k) ^ t / k) atTop (𝓝 0)) :
    AlgebraicIndependent (K[X])[X] (fun i => Y f (e i)) := by
  classical
  set d : ℕ → ℕ := fun k => (f k).natDegree with hd
  set y : ι → PowerSeries K[X] := fun i => Y f (e i) with hy
  rw [algebraicIndependent_iff]
  by_contra hcon
  push Not at hcon
  -- a relation of least degree
  obtain ⟨P, ⟨hP0, hPne⟩, hmin⟩ : ∃ P : MvPolynomial ι (K[X])[X],
      (MvPolynomial.aeval y P = 0 ∧ P ≠ 0) ∧ ∀ Q : MvPolynomial ι (K[X])[X],
        (MvPolynomial.aeval y Q = 0 ∧ Q ≠ 0) → P.totalDegree ≤ Q.totalDegree := by
    obtain ⟨P, hP, hm⟩ := (measure (MvPolynomial.totalDegree (σ := ι) (R := (K[X])[X]))).wf.has_min
      {P | MvPolynomial.aeval y P = 0 ∧ P ≠ 0} hcon
    exact ⟨P, hP, fun Q hQ => not_lt.1 (hm Q hQ)⟩
  have hinj : Function.Injective (algebraMap (K[X])[X] (PowerSeries K[X])) := by
    intro a b hab
    refine Polynomial.ext fun m => ?_
    have := congrArg (PowerSeries.coeff m) hab
    simpa [PowerSeries.algebraMap_apply'] using this
  obtain ⟨i₀, hi₀⟩ : ∃ i, MvPolynomial.pderiv i P ≠ 0 := by
    by_contra hc
    push Not at hc
    have hC := eq_C_of_pderiv_eq_zero P hc
    rw [hC, MvPolynomial.aeval_C] at hP0
    have := hinj (hP0.trans (map_zero _).symm)
    rw [this, map_zero] at hC
    exact hPne hC
  have hne : ∀ i, MvPolynomial.pderiv i P ≠ 0 → MvPolynomial.aeval y (MvPolynomial.pderiv i P) ≠ 0 :=
    fun i hi h0 => absurd (hmin _ ⟨h0, hi⟩) (not_le.2 (totalDegree_pderiv_lt P i hi))
  -- the least order `h`
  have hex : ∃ h, ∃ i, PowerSeries.coeff h (MvPolynomial.aeval y (MvPolynomial.pderiv i P)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne i₀ hi₀ (PowerSeries.ext fun h => by simpa using hc h i₀)
  set h := Nat.find hex with hh
  obtain ⟨i₁, hi₁⟩ := Nat.find_spec hex
  have hlow : ∀ m < h, ∀ i,
      PowerSeries.coeff m (MvPolynomial.aeval y (MvPolynomial.pderiv i P)) = 0 := by
    intro m hm i
    by_contra hc
    exact Nat.find_min hex hm ⟨i, hc⟩
  set p : ι → K[X] := fun i =>
    PowerSeries.coeff h (MvPolynomial.aeval y (MvPolynomial.pderiv i P)) with hp
  -- the top coefficients
  obtain ⟨i₂, hi₂m, hi₂⟩ := Finset.exists_max_image (Finset.univ.filter fun i => p i ≠ 0)
    (fun i => (p i).natDegree) ⟨i₁, by simpa using hi₁⟩
  have hp2 : p i₂ ≠ 0 := by simpa using hi₂m
  set E := (p i₂).natDegree with hEdef
  have hE : ∀ i, (p i).natDegree ≤ E := by
    intro i
    by_cases h0 : p i = 0
    · simp [h0]
    · exact hi₂ i (by simpa using h0)
  have hcne : ∃ i, (p i).coeff E ≠ 0 := ⟨i₂, by simpa [hEdef] using hp2⟩
  have hnv := monomials_nonvanish_field e he h1 h2 (fun i => (p i).coeff E) hcne
  set B : ℝ := (((Finset.range (h + 2)).sup d : ℕ) : ℝ) with hB
  obtain ⟨C, hC, hfilt⟩ := filt_aeval (B := B) (Nat.cast_nonneg _) P
  -- a record index `N`
  have hu : Tendsto (fun k : ℕ => (d (k + (h + 2)) : ℝ) / ((k : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (h1.comp (tendsto_add_atTop_nat (h + 2)))
    simp only [Function.comp_apply]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  obtain ⟨n, hrec, hnv', hbig⟩ := ((frequently_high_scores hu).and_eventually
    (((tendsto_add_atTop_nat (h + 2)).eventually hnv).and (hu.eventually_gt_atTop C))).exists
  set N := n + (h + 2) with hN
  set R : ℝ := (d N : ℝ) / ((n : ℝ) + 1) with hR
  have hR0 : 0 ≤ R := by positivity
  set G : ι → PowerSeries K[X] := fun i =>
    PowerSeries.mk fun k => if k < N then PowerSeries.coeff k (y i) else 0 with hG
  have hGf : ∀ i, Filt B R N h (G i) := by
    intro i m _
    have hr : 0 ≤ R * ((min m (N - 1) - (h + 1) : ℕ) : ℝ) := by positivity
    have hB0 : 0 ≤ B := Nat.cast_nonneg _
    simp only [hG, PowerSeries.coeff_mk]
    split_ifs with hmN
    · have hle : ((PowerSeries.coeff m (y i)).natDegree : ℝ) ≤ d m := by
        exact_mod_cast natDegree_coeff_Y_le f (e i) m
      refine hle.trans ?_
      by_cases hms : m < h + 2
      · have : (d m : ℝ) ≤ B := by
          rw [hB]
          exact_mod_cast Finset.le_sup (f := d) (Finset.mem_range.2 hms)
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + (h + 2) := ⟨m - (h + 2), by omega⟩
        have hk := hrec k (by omega)
        have e1 : min (k + (h + 2)) (N - 1) - (h + 1) = k + 1 := by omega
        rw [e1]
        have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have := (div_lt_iff₀ hk0).1 hk
        push_cast
        linarith
    · simp only [natDegree_zero, Nat.cast_zero]; linarith
  have hbound := hfilt R N h G hR0 hGf (N + h) le_rfl
  have eN : min (N + h) (N - 1) - (h + 1) = n := by omega
  rw [eN] at hbound
  -- the coefficient of `q^(N+h)` in the relation
  have hδ : ∀ i, (PowerSeries.X : PowerSeries K[X]) ^ N ∣ y i - G i := by
    intro i
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [hG, hm]
  have hT := taylor_dvd (R := (K[X])[X]) _ y (fun i => y i - G i) hδ P
  simp only [sub_sub_cancel] at hT
  rw [hP0, sub_zero, ← pow_add, PowerSeries.X_pow_dvd_iff] at hT
  have hT' := hT (N + h) (by omega)
  rw [map_add, map_sum] at hT'
  have hterm : ∀ i, PowerSeries.coeff (N + h)
      (MvPolynomial.aeval y (MvPolynomial.pderiv i P) * (y i - G i)) =
      p i * PowerSeries.coeff N (y i) := by
    intro i
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (h, N)
      (Finset.mem_antidiagonal.2 (by omega))]
    · simp [hG, hp]
    · intro x hx hxne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hxh : x.1 < h
      · rw [hlow _ hxh, zero_mul]
      · have : x.2 < N := by
          by_contra hc
          exact hxne (Prod.ext (by simp only; omega) (by simp only; omega))
        rw [PowerSeries.X_pow_dvd_iff.1 (hδ i) _ this, mul_zero]
  simp_rw [hterm] at hT'
  -- its degree
  have hdeg : d N + E ≤ (PowerSeries.coeff (N + h) (MvPolynomial.aeval G P)).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [eq_neg_of_add_eq_zero_left hT', coeff_neg, neg_ne_zero, finsetSum_coeff]
    have : ∀ i, (p i * PowerSeries.coeff N (y i)).coeff (d N + E) =
        ((p i).coeff E * ((d N : K) ^ (e i).1 * (N : K) ^ (e i).2)) * (f N).leadingCoeff := by
      intro i
      rw [add_comm (d N) E, coeff_mul_add_eq_of_natDegree_le (hE i) (natDegree_coeff_Y_le f (e i) N),
        coeff_coeff_Y, leadingCoeff]
      ring
    simp_rw [this]
    rw [← Finset.sum_mul]
    exact mul_ne_zero hnv' (leadingCoeff_ne_zero.2 (hf N))
  have h3 : (d N : ℝ) ≤ C + R * n := by
    have : ((d N + E : ℕ) : ℝ) ≤
        ((PowerSeries.coeff (N + h) (MvPolynomial.aeval G P)).natDegree : ℝ) := by exact_mod_cast hdeg
    push_cast at this
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have h4 : (d N : ℝ) = R * ((n : ℝ) + 1) := by rw [hR]; field_simp
  have h5 : C < R := hbig
  linarith

/-- Proposition 7 of the paper: the series `(z ∂_z)^i (q ∂_q)^j U` are algebraically independent
over `K[z][q]`, for `U = ∑ f_k(z) q^k`. -/
theorem crit {K : Type*} [Field K] [CharZero K] (f : ℕ → K[X]) (hf : ∀ k, f k ≠ 0)
    (h1 : Tendsto (fun k => ((f k).natDegree : ℝ) / k) atTop atTop)
    (h2 : ∀ t : ℕ, Tendsto (fun k => (((f k).natDegree : ℝ) / k) ^ t / k) atTop (𝓝 0)) :
    AlgebraicIndependent (K[X])[X] (Y f) := by
  rw [algebraicIndependent_iff]
  intro P hP
  obtain ⟨n, g, hg, Q, rfl⟩ := MvPolynomial.exists_fin_rename P
  rw [MvPolynomial.aeval_rename] at hP
  have := (algebraicIndependent_iff.1 (crit_finite g hg f hf h1 h2)) Q hP
  rw [this, map_zero]

end DS
