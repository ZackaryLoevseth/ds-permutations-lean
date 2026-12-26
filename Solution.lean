module

public import DS

/-! The proofs of the statements in `Challenge.lean`. The statements are the same, the proofs come from the library `DS`. -/

@[expose] public section

open Polynomial

namespace DS

/-- `λ₃(r)` is attained and is an upper bound, so it is the largest length. -/
theorem lam_largest {r : ℕ} (hr : 1 ≤ r) : IsGreatest {M | ∃ u : ℕ → Fin r, IsDS u M} (lam r) :=
  lam_isGreatest hr

/-- **Theorem 1, the formula.** With positive integers `A L`, `a n k` is the sum of `A L * binomial (n-1) (L-1)` over
`k + 1 ≤ L ≤ λ₃(k+1)`, for all `n ≥ 1`. -/
theorem theorem_one_formula (k : ℕ) : ∃ A : ℕ → ℕ, (∀ L ∈ Finset.Icc (k + 1) (lam (k + 1)), 0 < A L) ∧
    ∀ n, 1 ≤ n → a n k = ∑ L ∈ Finset.Icc (k + 1) (lam (k + 1)), A L * (n - 1).choose (L - 1) :=
  ⟨A (k + 1), fun _ hL => A_pos (by omega) (Finset.mem_Icc.1 hL).1 (Finset.mem_Icc.1 hL).2, fun n hn => theorem_1 n k hn⟩

/-- **Theorem 1, the degree.** For `n ≥ 1`, `a n k` is a polynomial in `n` of degree exactly `λ₃(k+1) - 1`. -/
theorem theorem_one_degree (k : ℕ) :
    ∃ P : ℚ[X], P.natDegree = lam (k + 1) - 1 ∧ ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = (a n k : ℚ) :=
  theorem_1_degree k

/-- How a polynomial in `K[x][q]` acts in Theorem 2(a): as the power series that it is. -/
theorem scalars (K : Type*) [Field K] :
    algebraMap K[X][X] (PowerSeries (PowerSeries K)) X = PowerSeries.X ∧
    algebraMap K[X][X] (PowerSeries (PowerSeries K)) (C X) = PowerSeries.C PowerSeries.X ∧
    ∀ c : K, algebraMap K[X][X] (PowerSeries (PowerSeries K)) (C (C c)) = PowerSeries.C (PowerSeries.C c) :=
  ⟨algebraMap_q K, algebraMap_x K, algebraMap_const K⟩

/-- **Theorem 2(a).** Over every field `K` of characteristic zero the series `∂_x^i ∂_q^j F`, `i, j ≥ 0`, are algebraically
independent over `K[x][q]`. By clearing denominators this is the same as independence over the field `K(x, q)`. -/
theorem theorem_two_a (K : Type*) [Field K] [CharZero K] :
    AlgebraicIndependent K[X][X] (fun b : ℕ × ℕ => (dx K)^[b.1] ((dq K)^[b.2] (F K))) :=
  theorem_2a K

/-- **Theorem 3 (He).** There are constants `0 < c < C` with `(c n / log n)^n ≤ aTot n ≤ (C n / log n)^n` for all `n ≥ 2`. -/
theorem theorem_three : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    (c * n / Real.log n) ^ n ≤ aTot n ∧ (aTot n : ℝ) ≤ (C * n / Real.log n) ^ n :=
  theorem_3

end DS
