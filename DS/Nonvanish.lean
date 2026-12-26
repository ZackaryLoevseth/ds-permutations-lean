module

public import DS.Defs

@[expose] public section

open Filter Topology

namespace DS

/-- Two different monomials in `d k` and `k`: the lexicographically smaller one (total degree
first, then the exponent of `d k`) is negligible. -/
lemma ratio_tendsto {d : ℕ → ℕ} (h1 : Tendsto (fun k => (d k : ℝ) / k) atTop atTop)
    (h2 : ∀ t : ℕ, Tendsto (fun k => ((d k : ℝ) / k) ^ t / k) atTop (𝓝 0))
    {a b a₀ b₀ : ℕ} (h : a + b < a₀ + b₀ ∨ (a + b = a₀ + b₀ ∧ a < a₀)) :
    Tendsto (fun k : ℕ => ((d k : ℝ) ^ a * (k : ℝ) ^ b) / ((d k : ℝ) ^ a₀ * (k : ℝ) ^ b₀))
      atTop (𝓝 0) := by
  have ev : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ (d k : ℝ) / k ∧ 1 ≤ k :=
    (h1.eventually_ge_atTop 1).and (eventually_ge_atTop 1)
  rcases h with h | ⟨h, h'⟩
  · refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ (h2 a)
    filter_upwards [ev] with k ⟨hy, hk⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set y : ℝ := (d k : ℝ) / k with hyd
    have hd : (d k : ℝ) = y * k := by rw [hyd]; field_simp
    have hy0 : 0 < y := by linarith
    rw [hd, div_le_div_iff₀ (by positivity) hk0]
    have e1 : (y * k) ^ a * (k : ℝ) ^ b * k = y ^ a * (k : ℝ) ^ (a + b + 1) := by ring
    have e2 : y ^ a * ((y * k) ^ a₀ * (k : ℝ) ^ b₀) = y ^ a * (y ^ a₀ * (k : ℝ) ^ (a₀ + b₀)) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (k : ℝ) ^ (a + b + 1) ≤ (k : ℝ) ^ (a₀ + b₀) := pow_le_pow_right₀ hk1 h
      _ ≤ y ^ a₀ * (k : ℝ) ^ (a₀ + b₀) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hy)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h'
    obtain rfl : b = b₀ + (t + 1) := by omega
    have : Tendsto (fun k : ℕ => (((d k : ℝ) / k) ^ (t + 1))⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (Nat.succ_ne_zero t)).comp h1).inv_tendsto_atTop
    refine this.congr' ?_
    filter_upwards [ev] with k ⟨hy, hk⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hd0 : (0 : ℝ) < d k := by
      by_contra hn
      have : (d k : ℝ) = 0 := le_antisymm (not_lt.1 hn) (Nat.cast_nonneg _)
      rw [this] at hy; norm_num at hy
    rw [div_pow, inv_div, div_eq_div_iff (by positivity) (by positivity)]
    ring

lemma monomials_nonvanish {ι : Type*} [Fintype ι] (e : ι → ℕ × ℕ) (he : Function.Injective e)
    {d : ℕ → ℕ} (h1 : Tendsto (fun k => (d k : ℝ) / k) atTop atTop)
    (h2 : ∀ t : ℕ, Tendsto (fun k => ((d k : ℝ) / k) ^ t / k) atTop (𝓝 0))
    (c : ι → ℝ) (hc : ∃ i, c i ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∑ i, c i * ((d k : ℝ) ^ (e i).1 * (k : ℝ) ^ (e i).2) ≠ 0 := by
  classical
  obtain ⟨i₁, hi₁⟩ := hc
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => c i ≠ 0)
    (fun i => toLex ((e i).1 + (e i).2, (e i).1)) ⟨i₁, by simp [hi₁]⟩
  have hc0 : c i₀ ≠ 0 := by simpa using hi₀
  have key : Tendsto (fun k : ℕ => ∑ i, c i * (((d k : ℝ) ^ (e i).1 * (k : ℝ) ^ (e i).2) /
      ((d k : ℝ) ^ (e i₀).1 * (k : ℝ) ^ (e i₀).2))) atTop
      (𝓝 (∑ i, if i = i₀ then c i₀ else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · subst hi
      refine (tendsto_const_nhds (x := c i)).congr' ?_
      filter_upwards [h1.eventually_ge_atTop 1, eventually_ge_atTop 1] with k hy hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hd0 : (0 : ℝ) < d k := by
        by_contra hn
        have : (d k : ℝ) = 0 := le_antisymm (not_lt.1 hn) (Nat.cast_nonneg _)
        rw [this] at hy; norm_num at hy
      rw [div_self (by positivity), mul_one]
    · by_cases hci : c i = 0
      · simp [hci]
      · have hle := hmax i (by simp [hci])
        rw [Prod.Lex.toLex_le_toLex] at hle
        have hne : e i ≠ e i₀ := fun h => hi (he h)
        have := ratio_tendsto h1 h2 (a := (e i).1) (b := (e i).2) (a₀ := (e i₀).1)
          (b₀ := (e i₀).2) (by
            rcases hle with h | ⟨h, h'⟩
            · exact Or.inl h
            · refine Or.inr ⟨h, lt_of_le_of_ne h' fun h'' => hne ?_⟩
              simp only at h h' h''
              ext
              · exact h''
              · omega)
        simpa using this.const_mul (c i)
  rw [Finset.sum_ite_eq' Finset.univ i₀, ite_eq_left (Finset.mem_univ _)] at key
  filter_upwards [key.eventually_ne hc0] with k hk h0
  apply hk
  have : ∑ i, c i * (((d k : ℝ) ^ (e i).1 * (k : ℝ) ^ (e i).2) /
      ((d k : ℝ) ^ (e i₀).1 * (k : ℝ) ^ (e i₀).2)) =
      (∑ i, c i * ((d k : ℝ) ^ (e i).1 * (k : ℝ) ^ (e i).2)) /
      ((d k : ℝ) ^ (e i₀).1 * (k : ℝ) ^ (e i₀).2) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h0, zero_div]

/-- The same for coefficients in any field of characteristic zero. -/
lemma monomials_nonvanish_field {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
    (e : ι → ℕ × ℕ) (he : Function.Injective e)
    {d : ℕ → ℕ} (h1 : Tendsto (fun k => (d k : ℝ) / k) atTop atTop)
    (h2 : ∀ t : ℕ, Tendsto (fun k => ((d k : ℝ) / k) ^ t / k) atTop (𝓝 0))
    (c : ι → K) (hc : ∃ i, c i ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∑ i, c i * ((d k : K) ^ (e i).1 * (k : K) ^ (e i).2) ≠ 0 := by
  obtain ⟨i₁, hi₁⟩ := hc
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ K, φ (c i₁) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₁ ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  have := monomials_nonvanish e he h1 h2 (fun i => ((φ (c i) : ℚ) : ℝ)) ⟨i₁, by simpa using hφ⟩
  filter_upwards [this] with k hk h0
  apply hk
  have h3 : φ (∑ i, c i * ((d k : K) ^ (e i).1 * (k : K) ^ (e i).2)) = 0 := by rw [h0, map_zero]
  rw [map_sum] at h3
  have h4 : ∀ i, φ (c i * ((d k : K) ^ (e i).1 * (k : K) ^ (e i).2)) =
      φ (c i) * ((d k : ℚ) ^ (e i).1 * (k : ℚ) ^ (e i).2) := by
    intro i
    have : c i * ((d k : K) ^ (e i).1 * (k : K) ^ (e i).2) =
        ((d k : ℚ) ^ (e i).1 * (k : ℚ) ^ (e i).2) • c i := by
      rw [Algebra.smul_def]; push_cast; ring
    rw [this, map_smul, smul_eq_mul, mul_comm]
  simp_rw [h4] at h3
  exact_mod_cast h3

end DS
