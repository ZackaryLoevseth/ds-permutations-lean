module

public import DS.Growth
public import DS.Degree
public import DS.Rate

@[expose] public section

/-!
# Permutations avoiding 13-24: the statements

Everything needed to read the statements is repeated here in the order of the paper; the
definitions are in `Words.lean` (`Contains1324`, `Des`, `a`, `A`), `Longest.lean` (`IsDS`, `lam`),
`Main.lean` (`F`, `dx`, `dq`, `V`) and `Count.lean` (`aTot`).
-/

open Polynomial

namespace DS

/-- The definition of the pattern, spelled out on the smallest example: `1 3 2 4` contains 13-24. -/
example : Contains1324 (Equiv.swap (1 : Fin 4) 2) :=
  ⟨0, 2, by norm_num, by norm_num, by decide, by decide, by decide⟩

/-- **Theorem 1.** For `n ≥ 1` the number `a n k` of permutations of `n` letters that avoid 13-24
and have `k` descents is `∑ A (k+1) L * binomial (n-1) (L-1)` over `k+1 ≤ L ≤ λ₃(k+1)`, with positive
integers `A (k+1) L`, and it is a polynomial in `n` of degree exactly `λ₃(k+1) - 1`. -/
theorem Theorem_1 (k : ℕ) :
    (∀ L ∈ Finset.Icc (k + 1) (lam (k + 1)), 0 < A (k + 1) L) ∧
    (∀ n, 1 ≤ n → a n k =
      ∑ L ∈ Finset.Icc (k + 1) (lam (k + 1)), A (k + 1) L * (n - 1).choose (L - 1)) ∧
    ∃ P : ℚ[X], P.natDegree = lam (k + 1) - 1 ∧
      ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = (a n k : ℚ) :=
  ⟨fun _ hL => A_pos (by omega) (Finset.mem_Icc.1 hL).1 (Finset.mem_Icc.1 hL).2,
    fun n hn => theorem_1 n k hn, theorem_1_degree k⟩

/-- `λ₃` is attained and is an upper bound, so it is the largest length. -/
theorem lam_isGreatest {r : ℕ} (hr : 1 ≤ r) :
    IsGreatest {M | ∃ u : ℕ → Fin r, IsDS u M} (lam r) :=
  ⟨exists_ds_lam hr, fun _ ⟨_, h⟩ => h.le_lam⟩

section
variable (K : Type*) [Field K]

/-- The coefficients of `F`. -/
theorem coeff_F (n k : ℕ) : PowerSeries.coeff n (PowerSeries.coeff k (F K)) =
    if n = 0 then 0 else (a n k : K) := by simp [F]

/-- In Theorem 2 a polynomial in `K[x][q]` acts as the power series that it is. -/
theorem algebraMap_q : algebraMap K[X][X] (PowerSeries (PowerSeries K)) X = PowerSeries.X := by
  simp [PowerSeries.algebraMap_apply']

theorem algebraMap_x : algebraMap K[X][X] (PowerSeries (PowerSeries K)) (C X) =
    PowerSeries.C PowerSeries.X := by
  simp [PowerSeries.algebraMap_apply']

theorem algebraMap_const (c : K) : algebraMap K[X][X] (PowerSeries (PowerSeries K)) (C (C c)) =
    PowerSeries.C (PowerSeries.C c) := by
  simp [PowerSeries.algebraMap_apply']

/-- The coefficients of `∂_x^i ∂_q^j F`. -/
theorem coeff_V_succ (n k : ℕ) (G : PowerSeries (PowerSeries K)) :
    PowerSeries.coeff n (PowerSeries.coeff k (dx K G)) =
      PowerSeries.coeff (n + 1) (PowerSeries.coeff k G) * (n + 1) ∧
    PowerSeries.coeff n (PowerSeries.coeff k (dq K G)) =
      PowerSeries.coeff n (PowerSeries.coeff (k + 1) G) * (k + 1) := by
  constructor
  · simp [dx, PowerSeries.coeff_derivative]
  · have e : ((k : PowerSeries K) + 1) = PowerSeries.C ((k : K) + 1) := by simp
    simp only [dq, PowerSeries.coeff_derivative]
    rw [e, PowerSeries.coeff_mul_C]

/-- **Theorem 2(a).** Over every field `K` of characteristic zero the series `∂_x^i ∂_q^j F`,
`i, j ≥ 0`, are algebraically independent over `K[x][q]`. (Clearing denominators, this is the same as
independence over the field `K(x,q)`.) -/
theorem Theorem_2a [CharZero K] :
    AlgebraicIndependent K[X][X]
      (fun b : ℕ × ℕ => (dx K)^[b.1] ((dq K)^[b.2] (F K))) :=
  theorem_2a K

end

/-- **Theorem 3.** There are constants `0 < c < C` with
`(c n / log n)^n ≤ aTot n ≤ (C n / log n)^n` for all `n ≥ 2`. -/
theorem Theorem_3 : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    (c * n / Real.log n) ^ n ≤ aTot n ∧ (aTot n : ℝ) ≤ (C * n / Real.log n) ^ n :=
  theorem_3

end DS
