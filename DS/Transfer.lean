module

public import DS.Crit

@[expose] public section

open Polynomial

namespace DS

/-- If algebraically independent `y` are linear combinations of equally many `y'`, then the `y'`
are algebraically independent. -/
lemma algInd_of_linear {R S ι : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Fintype ι] (y y' : ι → S) (N : Matrix ι ι R)
    (hy : AlgebraicIndependent R y) (h : ∀ i, y i = ∑ j, algebraMap R S (N i j) * y' j) :
    AlgebraicIndependent R y' := by
  classical
  have hdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have h1 : ∑ i, algebraMap R S (v i) * y i = 0 := by
      simp_rw [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h2 : ∑ i, v i * N i j = 0 := by
        have := congrFun hvN j
        simpa [Matrix.vecMul, dotProduct] using this
      calc ∑ i, algebraMap R S (v i) * (algebraMap R S (N i j) * y' j)
          = algebraMap R S (∑ i, v i * N i j) * y' j := by
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
        _ = 0 := by rw [h2, map_zero, zero_mul]
    have h3 := hy.linearIndependent
    rw [Fintype.linearIndependent_iff] at h3
    exact hv (funext (h3 v (by simpa [Algebra.smul_def] using h1)))
  set ψ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (N i j) * MvPolynomial.X j with hψ
  have hcomp : ∀ p, MvPolynomial.aeval y' (ψ p) = MvPolynomial.aeval y p := by
    intro p
    have : (MvPolynomial.aeval y').comp ψ = MvPolynomial.aeval (R := R) y := by
      ext i
      simp [hψ, h, map_sum]
    exact DFunLike.congr_fun this p
  -- up to powers of the determinant `ψ` is surjective
  have hsurj : ∀ p : MvPolynomial ι R, ∃ (k : ℕ) (p' : MvPolynomial ι R),
      ψ p' = MvPolynomial.C (N.det ^ k) * p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0, MvPolynomial.C a, by simp [hψ]⟩
    | add p q hp hq =>
      obtain ⟨k, p', hp⟩ := hp
      obtain ⟨l, q', hq⟩ := hq
      refine ⟨k + l, MvPolynomial.C (N.det ^ l) * p' + MvPolynomial.C (N.det ^ k) * q', ?_⟩
      have hC : ∀ c, ψ (MvPolynomial.C c) = MvPolynomial.C c := fun c => by simp [hψ]
      rw [map_add, map_mul, map_mul, hp, hq, hC, hC, pow_add, map_mul]
      ring
    | mul_X p n hp =>
      obtain ⟨k, p', hp⟩ := hp
      refine ⟨k + 1, p' * ∑ i, MvPolynomial.C (N.adjugate n i) * MvPolynomial.X i, ?_⟩
      have hC : ∀ c, ψ (MvPolynomial.C c) = MvPolynomial.C c := fun c => by simp [hψ]
      have h1 : ψ (∑ i, MvPolynomial.C (N.adjugate n i) * MvPolynomial.X i)
          = MvPolynomial.C N.det * MvPolynomial.X n := by
        rw [map_sum]
        have : ∀ i, ψ (MvPolynomial.C (N.adjugate n i) * MvPolynomial.X i)
            = ∑ j, MvPolynomial.C (N.adjugate n i * N i j) * MvPolynomial.X j := by
          intro i
          rw [map_mul, hC, hψ, MvPolynomial.aeval_X, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        simp_rw [this]
        rw [Finset.sum_comm]
        have h2 : ∀ j, ∑ i, N.adjugate n i * N i j = if n = j then N.det else 0 := by
          intro j
          have := congrFun (congrFun (Matrix.adjugate_mul N) n) j
          rw [Matrix.mul_apply] at this
          rw [this, Matrix.smul_apply, Matrix.one_apply]
          simp
        simp_rw [← Finset.sum_mul, ← map_sum, h2]
        simp [apply_ite MvPolynomial.C, ite_mul]
      rw [map_mul, hp, h1, pow_succ, map_mul]
      ring
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨k, p', hp'⟩ := hsurj p
  have h1 : MvPolynomial.aeval y p' = 0 := by
    rw [← hcomp, hp', map_mul, hp, mul_zero]
  rw [(algebraicIndependent_iff.1 hy) p' h1, map_zero] at hp'
  rcases mul_eq_zero.1 hp'.symm with h2 | h2
  · rw [MvPolynomial.C_eq_zero] at h2
    exact absurd h2 (pow_ne_zero _ hdet)
  · exact h2

/-! ### The substitution `z = x / (1 - x)` -/

section
variable (K : Type*) [Field K]

/-- `1 / (1 - x)`. -/
noncomputable def geo : PowerSeries K := PowerSeries.mk 1

lemma geo_mul : geo K * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one K

/-- `x / (1 - x)`. -/
noncomputable def zz : PowerSeries K := PowerSeries.X * geo K

lemma geo_eq : geo K = 1 + zz K := by
  have := geo_mul K
  unfold zz
  linear_combination this

/-- `p(z) ↦ p(x / (1 - x))`. -/
noncomputable def sub : K[X] →+* PowerSeries K := (Polynomial.aeval (R := K) (zz K)).toRingHom

lemma sub_apply (p : K[X]) : sub K p = Polynomial.aeval (zz K) p := rfl

lemma constantCoeff_zz : PowerSeries.constantCoeff (zz K) = 0 := by simp [zz]

lemma zz_ne_zero : zz K ≠ 0 := by
  intro h
  have := geo_eq K
  rw [h, add_zero] at this
  have h2 := congrArg (PowerSeries.coeff 1) this
  simp [geo, PowerSeries.coeff_one] at h2

lemma sub_injective : Function.Injective (sub K) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨q, hq, hq0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hne 0
  rw [map_zero, sub_zero] at hq hq0
  rw [sub_apply, hq, map_mul, map_pow, Polynomial.aeval_X] at hp
  rcases mul_eq_zero.1 hp with h | h
  · exact pow_ne_zero _ (zz_ne_zero K) h
  · apply hq0
    rw [Polynomial.X_dvd_iff]
    have h1 := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, constantCoeff_zz,
      Polynomial.eval₂_at_zero] at h1
    simpa using h1

/-- `x (1 - x) d/dx`. -/
noncomputable def dd (g : PowerSeries K) : PowerSeries K :=
  PowerSeries.X * (1 - PowerSeries.X) * (PowerSeries.derivative (R := K)) g

lemma dd_zz : dd K (zz K) = zz K := by
  have h1 := geo_mul K
  have h2 := congrArg ((PowerSeries.derivative (R := K))) h1
  rw [Derivation.leibniz] at h2
  simp only [map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X, smul_eq_mul] at h2
  unfold dd zz
  rw [Derivation.leibniz, PowerSeries.derivative_X]
  simp only [smul_eq_mul]
  linear_combination PowerSeries.X ^ 2 * h2 + (PowerSeries.X : PowerSeries K) * h1 * 0

lemma sub_Eop (p : K[X]) : sub K (Eop p) = dd K (sub K p) := by
  have h1 : (PowerSeries.derivative (R := K)) (Polynomial.aeval (zz K) p) =
      Polynomial.aeval (zz K) (derivative p) * (PowerSeries.derivative (R := K)) (zz K) := by
    have := ((PowerSeries.derivative (R := K))).map_aeval p (zz K)
    rw [this, smul_eq_mul]
  have h2 := dd_zz K
  unfold dd at h2 ⊢
  rw [sub_apply, sub_apply, h1, Eop, map_mul, Polynomial.aeval_X]
  linear_combination -(Polynomial.aeval (zz K) (derivative p)) * h2

lemma sub_Eop_iterate (p : K[X]) (i : ℕ) : sub K (Eop^[i] p) = (dd K)^[i] (sub K p) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sub_Eop, ih]

/-- The substitution in every coefficient of a series in `q`. -/
noncomputable def subq : PowerSeries K[X] →+* PowerSeries (PowerSeries K) := PowerSeries.map (sub K)

lemma subq_injective : Function.Injective (subq K) := by
  intro A B h
  ext1 m
  apply sub_injective K
  have := congrArg (PowerSeries.coeff m) h
  simpa [subq] using this

/-- Independence over `K[z][q]` gives independence over `K[x][q]` after the substitution. -/
lemma transfer {ι : Type*} (y : ι → PowerSeries K[X]) (hy : AlgebraicIndependent (K[X])[X] y) :
    AlgebraicIndependent (K[X])[X] (fun i => subq K (y i)) := by
  classical
  set u : (PowerSeries (PowerSeries K)) := PowerSeries.C (geo K) with hu
  set α : (K[X])[X] →+* (PowerSeries (PowerSeries K)) := (subq K).comp (algebraMap (K[X])[X] (PowerSeries K[X])) with hα
  set β : (K[X])[X] →+* (PowerSeries (PowerSeries K)) := algebraMap (K[X])[X] (PowerSeries (PowerSeries K)) with hβ
  have hαX : α X = PowerSeries.X := by
    simp [hα, subq, PowerSeries.algebraMap_apply']
  have hβX : β X = PowerSeries.X := by
    simp [hβ, PowerSeries.algebraMap_apply']
  have hαC : ∀ p : K[X], α (C p) = PowerSeries.C (sub K p) := by
    intro p; simp [hα, subq, PowerSeries.algebraMap_apply']
  have hβC : ∀ p : K[X], β (C p) = PowerSeries.C (p : PowerSeries K) := by
    intro p; simp [hβ, PowerSeries.algebraMap_apply']
  have hαu : α (C (1 + X)) = u := by
    rw [hαC, hu, geo_eq, sub_apply]; simp
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := geo_mul K
    have h3 : geo K = 0 := by
      have := congrArg (PowerSeries.constantCoeff (R := PowerSeries K)) h
      simpa [hu] using this
    rw [h3, zero_mul] at h2
    exact zero_ne_one h2
  -- the good elements form a subring
  let G : MvPolynomial ι (PowerSeries (PowerSeries K)) → Prop := fun w =>
    ∃ (m : ℕ) (p' : MvPolynomial ι (K[X])[X]), MvPolynomial.map α p' = MvPolynomial.C (u ^ m) * w
  have hshift : ∀ (m l : ℕ) (p' : MvPolynomial ι (K[X])[X]) (w : MvPolynomial ι (PowerSeries (PowerSeries K))),
      MvPolynomial.map α p' = MvPolynomial.C (u ^ m) * w →
      MvPolynomial.map α (MvPolynomial.C ((C (1 + X) : (K[X])[X]) ^ l) * p') = MvPolynomial.C (u ^ (m + l)) * w := by
    intro m l p' w h
    rw [map_mul, h, MvPolynomial.map_C, map_pow, hαu, pow_add, map_mul]
    ring
  have Gadd : ∀ v w, G v → G w → G (v + w) := by
    rintro v w ⟨m, p, hp⟩ ⟨l, q, hq⟩
    refine ⟨m + l, MvPolynomial.C ((C (1 + X) : (K[X])[X]) ^ l) * p + MvPolynomial.C ((C (1 + X) : (K[X])[X]) ^ m) * q, ?_⟩
    rw [map_add, hshift m l p v hp, hshift l m q w hq, add_comm l m]
    ring
  have Gmul : ∀ v w, G v → G w → G (v * w) := by
    rintro v w ⟨m, p, hp⟩ ⟨l, q, hq⟩
    refine ⟨m + l, p * q, ?_⟩
    rw [map_mul, hp, hq, pow_add, map_mul]
    ring
  have Gall : ∀ p : MvPolynomial ι (K[X])[X], G (MvPolynomial.map β p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | add p q hp hq => rw [map_add]; exact Gadd _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul, MvPolynomial.map_X]
      exact Gmul _ _ hp ⟨0, MvPolynomial.X n, by simp⟩
    | C c =>
      rw [MvPolynomial.map_C]
      induction c using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add]; exact Gadd _ _ hp hq
      | monomial n c =>
        have hX : G (MvPolynomial.C (PowerSeries.X : (PowerSeries (PowerSeries K)))) :=
          ⟨0, MvPolynomial.C X, by rw [MvPolynomial.map_C, hαX]; simp⟩
        have hXn : ∀ n : ℕ, G (MvPolynomial.C ((PowerSeries.X : (PowerSeries (PowerSeries K))) ^ n)) := by
          intro n
          induction n with
          | zero => exact ⟨0, 1, by simp⟩
          | succ n ih => rw [pow_succ, map_mul]; exact Gmul _ _ ih hX
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hβX, map_mul]
        refine Gmul _ _ ?_ (hXn n)
        rw [hβC]
        induction c using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [Polynomial.coe_add, map_add, map_add]; exact Gadd _ _ hp hq
        | monomial n c =>
          have hx : G (MvPolynomial.C (PowerSeries.C (PowerSeries.X : PowerSeries K) : (PowerSeries (PowerSeries K)))) := by
            refine ⟨1, MvPolynomial.C (C X), ?_⟩
            rw [MvPolynomial.map_C, hαC, sub_apply, Polynomial.aeval_X, pow_one, ← map_mul, hu,
              ← map_mul]
            unfold zz
            rw [mul_comm]
          have hxn : ∀ n : ℕ,
              G (MvPolynomial.C (PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ n) : (PowerSeries (PowerSeries K)))) := by
            intro n
            induction n with
            | zero => exact ⟨0, 1, by simp⟩
            | succ n ih => rw [pow_succ, map_mul, map_mul]; exact Gmul _ _ ih hx
          have hc : G (MvPolynomial.C (PowerSeries.C (PowerSeries.C c : PowerSeries K) : (PowerSeries (PowerSeries K)))) := by
            refine ⟨0, MvPolynomial.C (C (C c)), ?_⟩
            rw [MvPolynomial.map_C, hαC, sub_apply, Polynomial.aeval_C]
            simp
          rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
            Polynomial.coe_C, map_mul, map_mul]
          exact Gmul _ _ hc (hxn n)
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨m, p', hp'⟩ := Gall p
  have h1 : subq K (MvPolynomial.aeval y p') = 0 := by
    have e1 : subq K (MvPolynomial.aeval y p') =
        MvPolynomial.eval (fun i => subq K (y i)) (MvPolynomial.map α p') := by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have e2 : MvPolynomial.aeval (fun i => subq K (y i)) p =
        MvPolynomial.eval (fun i => subq K (y i)) (MvPolynomial.map β p) := by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rw [e1, hp', map_mul, ← e2, hp, mul_zero]
  have h2 := (algebraicIndependent_iff.1 hy) p' (subq_injective K (h1.trans (map_zero _).symm))
  rw [h2, map_zero] at hp'
  rcases mul_eq_zero.1 hp'.symm with h3 | h3
  · rw [MvPolynomial.C_eq_zero] at h3
    exact absurd h3 (pow_ne_zero _ hu0)
  · have hβinj : Function.Injective β := by
      intro c d hcd
      refine Polynomial.ext fun n => ?_
      have := congrArg (PowerSeries.coeff n) hcd
      simp only [hβ, PowerSeries.algebraMap_apply', PowerSeries.coeff_map, Polynomial.coeff_coe] at this
      exact Polynomial.coe_injective K (by simpa using this)
    exact MvPolynomial.map_injective β hβinj (h3.trans (map_zero _).symm)
end

end DS
