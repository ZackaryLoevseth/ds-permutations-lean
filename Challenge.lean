module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Permutations avoiding 13-24: Davenport-Schinzel degrees and differential transcendence

Statements of the paper with this title (Z. Loevseth, 2026, https://hexagonmath.org/2612.08534) and all definitions that they
need. `Solution.lean` proves them.

**The objects.** A permutation contains the vincular pattern 13-24 if it has two adjacent pairs, the first one ending before the
second one starts, with values `σ i < σ j < σ (i+1) < σ (j+1)`. `a n k` counts the permutations of `n` letters that avoid the
pattern and have `k` descents, `F(x, q) = ∑ a n k q^k x^n` is the generating function, and `λ₃(r)` is the largest length of a
Davenport-Schinzel sequence of order three over `r` letters.

**What is proved.** For fixed `k`, `a n k` is a polynomial in `n` of degree exactly `λ₃(k+1) - 1`. All mixed partial derivatives of
`F` are algebraically independent over the polynomials in `x` and `q`. The number of all avoiders is `(n / log n)^n` up to a
factor between `c^n` and `C^n`. The last statement is a theorem of Z. He (2026), who has a sharper form.

**Not stated here.** Theorem 2(b), 2(c), Corollary 4 and Remark 5 of the paper, the known formula `λ₃(r) = 2 r α(r) + O(r)`, and the
known fact that 24-13 has the same numbers.
-/

@[expose] public section

open Polynomial

namespace DS

/-! ### Permutations -/

/-- `σ` contains the vincular pattern 13-24: there are `i, j` with `i + 1 < j`, `j + 1 < n` and
`σ i < σ j < σ (i+1) < σ (j+1)`. -/
def Contains1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (i j : ℕ) (hij : i + 1 < j) (hj : j + 1 < n),
    σ ⟨i, Nat.lt_of_succ_lt (hij.trans (Nat.lt_of_succ_lt hj))⟩ < σ ⟨j, Nat.lt_of_succ_lt hj⟩ ∧
      σ ⟨j, Nat.lt_of_succ_lt hj⟩ < σ ⟨i + 1, hij.trans (Nat.lt_of_succ_lt hj)⟩ ∧
      σ ⟨i + 1, hij.trans (Nat.lt_of_succ_lt hj)⟩ < σ ⟨j + 1, hj⟩

open Classical in
/-- The set of descents (positions counted from 0). -/
noncomputable def Des {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range (n - 1)).filter fun i => ∃ h : i + 1 < n, σ ⟨i + 1, h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩

open Classical in
/-- `a n k`: the number of permutations of `n` letters that avoid 13-24 and have `k` descents. -/
noncomputable def a (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (Des σ).card = k ∧ ¬ Contains1324 σ).card

open Classical in
/-- The number of permutations of `n` letters that avoid 13-24. -/
noncomputable def aTot (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ¬ Contains1324 σ).card

/-! ### Davenport-Schinzel sequences of order three -/

/-- `u 0, …, u (M-1)` is a Davenport–Schinzel sequence of order 3: no two adjacent letters are
equal and there is no `x y x y x` with `x ≠ y`. -/
def IsDS {α : Type*} (u : ℕ → α) (M : ℕ) : Prop :=
  (∀ i, i + 1 < M → u i ≠ u (i + 1)) ∧
  ∀ a b c d e, a < b → b < c → c < d → d < e → e < M →
    u a = u c → u c = u e → u b = u d → u a = u b

/-- `λ₃(r)`: the largest length of a Davenport–Schinzel sequence of order 3 over `r` letters. -/
noncomputable def lam (r : ℕ) : ℕ := sSup {M | ∃ u : ℕ → Fin r, IsDS u M}

/-! ### The generating function -/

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

end

/-! ### The statements -/

/-- `λ₃(r)` is attained and is an upper bound, so it is the largest length. -/
theorem lam_largest {r : ℕ} (hr : 1 ≤ r) : IsGreatest {M | ∃ u : ℕ → Fin r, IsDS u M} (lam r) := by
  sorry

/-- **Theorem 1, the formula.** With positive integers `A L`, `a n k` is the sum of `A L * binomial (n-1) (L-1)` over
`k + 1 ≤ L ≤ λ₃(k+1)`, for all `n ≥ 1`. -/
theorem theorem_one_formula (k : ℕ) : ∃ A : ℕ → ℕ, (∀ L ∈ Finset.Icc (k + 1) (lam (k + 1)), 0 < A L) ∧
    ∀ n, 1 ≤ n → a n k = ∑ L ∈ Finset.Icc (k + 1) (lam (k + 1)), A L * (n - 1).choose (L - 1) := by
  sorry

/-- **Theorem 1, the degree.** For `n ≥ 1`, `a n k` is a polynomial in `n` of degree exactly `λ₃(k+1) - 1`. -/
theorem theorem_one_degree (k : ℕ) :
    ∃ P : ℚ[X], P.natDegree = lam (k + 1) - 1 ∧ ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = (a n k : ℚ) := by
  sorry

/-- How a polynomial in `K[x][q]` acts in Theorem 2(a): as the power series that it is. -/
theorem scalars (K : Type*) [Field K] :
    algebraMap K[X][X] (PowerSeries (PowerSeries K)) X = PowerSeries.X ∧
    algebraMap K[X][X] (PowerSeries (PowerSeries K)) (C X) = PowerSeries.C PowerSeries.X ∧
    ∀ c : K, algebraMap K[X][X] (PowerSeries (PowerSeries K)) (C (C c)) = PowerSeries.C (PowerSeries.C c) := by
  sorry

/-- **Theorem 2(a).** Over every field `K` of characteristic zero the series `∂_x^i ∂_q^j F`, `i, j ≥ 0`, are algebraically
independent over `K[x][q]`. By clearing denominators this is the same as independence over the field `K(x, q)`. -/
theorem theorem_two_a (K : Type*) [Field K] [CharZero K] :
    AlgebraicIndependent K[X][X] (fun b : ℕ × ℕ => (dx K)^[b.1] ((dq K)^[b.2] (F K))) := by
  sorry

/-- **Theorem 3 (He).** There are constants `0 < c < C` with `(c n / log n)^n ≤ aTot n ≤ (C n / log n)^n` for all `n ≥ 2`. -/
theorem theorem_three : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    (c * n / Real.log n) ^ n ≤ aTot n ∧ (aTot n : ℝ) ≤ (C * n / Real.log n) ^ n := by
  sorry

end DS
