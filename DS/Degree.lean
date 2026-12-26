module

public import DS.Longest
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section

open Polynomial

namespace DS

/-- `binomial(X - 1, m)` as a polynomial. -/
noncomputable def bp (m : ℕ) : ℚ[X] := C ((m.factorial : ℚ)⁻¹) * (descPochhammer ℚ m).comp (X - C 1)

lemma bp_natDegree (m : ℕ) : (bp m).natDegree = m := by
  unfold bp
  rw [natDegree_C_mul (inv_ne_zero (by exact_mod_cast m.factorial_ne_zero)), natDegree_comp,
    descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

lemma bp_eval (m n : ℕ) (hn : 1 ≤ n) : (bp m).eval (n : ℚ) = ((n - 1).choose m : ℚ) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h : ((n + 1 : ℕ) : ℚ) - 1 = (n : ℚ) := by push_cast; ring
  unfold bp
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C, h,
    descPochhammer_eval_eq_descFactorial, Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose]
  have : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  push_cast
  field_simp

/-- **Theorem 1**, last sentence: for fixed `k` the number of permutations of `n ≥ 1` letters that
avoid 13-24 and have `k` descents is a polynomial in `n` of degree exactly `λ₃(k+1) - 1`. -/
theorem theorem_1_degree (k : ℕ) :
    ∃ P : ℚ[X], P.natDegree = lam (k + 1) - 1 ∧ ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = (a n k : ℚ) := by
  have hl : k + 1 ≤ lam (k + 1) := le_lam (by omega)
  set P : ℚ[X] := ∑ L ∈ Finset.Icc (k + 1) (lam (k + 1)), C (A (k + 1) L : ℚ) * bp (L - 1) with hP
  have hcoeff : P.coeff (lam (k + 1) - 1) ≠ 0 := by
    rw [hP, finsetSum_coeff, Finset.sum_eq_single (lam (k + 1))]
    · rw [coeff_C_mul]
      refine mul_ne_zero ?_ ?_
      · exact_mod_cast (A_pos (by omega) hl le_rfl).ne'
      · have h1 := bp_natDegree (lam (k + 1) - 1)
        have h2 : bp (lam (k + 1) - 1) ≠ 0 := by
          intro h0
          have := bp_eval (lam (k + 1) - 1) (lam (k + 1)) (by omega)
          rw [h0, eval_zero, Nat.choose_self] at this
          norm_num at this
        have h3 := leadingCoeff_ne_zero.2 h2
        rwa [leadingCoeff, h1] at h3
    · intro L hL hne
      rw [Finset.mem_Icc] at hL
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [bp_natDegree]; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨hl, le_rfl⟩) h
  refine ⟨P, le_antisymm ?_ (le_natDegree_of_ne_zero hcoeff), fun n hn => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun L hL => ?_
    rw [Finset.mem_Icc] at hL
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [bp_natDegree]; omega
  · rw [theorem_1 n k hn, hP, eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [eval_mul, eval_C, bp_eval _ _ hn]

end DS
