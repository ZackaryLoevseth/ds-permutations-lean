module

public import DS.Words

@[expose] public section

namespace DS

/-! ### Sets of cells -/

lemma div_eq_dist {g x y : ℕ} (hg : 0 < g) (h : x / g = y / g) (hxy : x < y) : y - x < g := by
  have h1 := Nat.div_add_mod x g
  have h2 := Nat.div_add_mod y g
  have h3 := Nat.mod_lt x hg
  have h4 := Nat.mod_lt y hg
  rw [h] at h1
  omega

lemma card_cells {s : ℕ} (O : Finset (Fin s × Fin s × Fin s)) (h1 : ∀ c ∈ O, c.2.1 ≤ c.2.2)
    (h2 : ∀ c ∈ O, ∀ c' ∈ O, c.1 < c'.1 →
      ¬ (c.2.1 < c'.2.1 ∧ c'.2.1 < c.2.2 ∧ c.2.2 < c'.2.2)) :
    O.card ≤ ∑ g ∈ Finset.range s, 2 * s * (s / max g 1 + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c => (c.2.2 : ℕ) - (c.2.1 : ℕ))
    (t := Finset.range s) (by
      intro c _
      have := c.2.2.2
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)]
  refine Finset.sum_le_sum fun g _ => ?_
  have e : 2 * s * (s / max g 1 + 1) =
      (Finset.range (2 * s) ×ˢ Finset.range (s / max g 1 + 1)).card := by simp
  rw [e]
  have hg' : 0 < max g 1 := by omega
  refine Finset.card_le_card_of_injOn
    (fun c => ((c.2.1 : ℕ) + s - (c.1 : ℕ), (c.1 : ℕ) / max g 1)) ?_ ?_
  · intro c _
    have h3 := c.1.2
    have h4 := c.2.1.2
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by omega, Nat.lt_succ_of_le (Nat.div_le_div_right h3.le)⟩
  · have key : ∀ c ∈ O, ∀ c' ∈ O, (c.2.2 : ℕ) - (c.2.1 : ℕ) = g → (c'.2.2 : ℕ) - (c'.2.1 : ℕ) = g →
        (c.2.1 : ℕ) + s - (c.1 : ℕ) = (c'.2.1 : ℕ) + s - (c'.1 : ℕ) →
        (c.1 : ℕ) / max g 1 = (c'.1 : ℕ) / max g 1 → ¬ c.1 < c'.1 := by
      intro c hc c' hc' hg1 hg2 e1 e2 hlt
      have d := div_eq_dist hg' e2 (Fin.lt_def.1 hlt)
      have h3 := Fin.lt_def.1 hlt
      have h4 := Fin.le_def.1 (h1 c hc)
      have h5 := Fin.le_def.1 (h1 c' hc')
      have h6 := c'.1.2
      refine h2 c hc c' hc' hlt ⟨Fin.lt_def.2 ?_, Fin.lt_def.2 ?_, Fin.lt_def.2 ?_⟩ <;> omega
    intro c hc c' hc' he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc hc'
    simp only [Prod.mk.injEq] at he
    have k1 := key c hc.1 c' hc'.1 hc.2 hc'.2 he.1 he.2
    have k2 := key c' hc'.1 c hc.1 hc'.2 hc.2 he.1.symm he.2.symm
    have h0 : c.1 = c'.1 := le_antisymm (not_lt.1 k2) (not_lt.1 k1)
    have h3 := c.1.2
    have h4 := Fin.le_def.1 (h1 c hc.1)
    have h5 := Fin.le_def.1 (h1 c' hc'.1)
    have e1 := he.1
    rw [h0] at e1
    have h6 := c'.1.2
    have e2 : (c.2.1 : ℕ) = c'.2.1 := by omega
    exact Prod.ext h0 (Prod.ext (Fin.ext e2) (Fin.ext (by have := hc.2; have := hc'.2; omega)))

/-! ### Sequences of pairs without a crossing -/

/-- Pairs `x < y`, and no earlier pair crosses a later pair from below. -/
def NC {t n : ℕ} (h : Fin t → Fin n × Fin n) : Prop :=
  (∀ i, (h i).1 < (h i).2) ∧
  ∀ i j, i < j → ¬ ((h i).1 < (h j).1 ∧ (h j).1 < (h i).2 ∧ (h i).2 < (h j).2)

/-- The inequality between the means, in the form used. -/
lemma prod_le_pow {ι : Type*} (S : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ S, 0 ≤ y i) {Y : ℝ}
    (hY : 0 < Y) (h : ∑ i ∈ S, y i ≤ Y * S.card) : ∏ i ∈ S, y i ≤ Y ^ S.card := by
  have h1 : ∀ i ∈ S, y i ≤ Y * Real.exp (y i / Y - 1) := by
    intro i _
    have := Real.add_one_le_exp (y i / Y - 1)
    have h2 : y i / Y ≤ Real.exp (y i / Y - 1) := by linarith
    calc y i = Y * (y i / Y) := by field_simp
      _ ≤ _ := by gcongr
  calc ∏ i ∈ S, y i ≤ ∏ i ∈ S, Y * Real.exp (y i / Y - 1) := Finset.prod_le_prod₀ hy h1
    _ = Y ^ S.card * Real.exp (∑ i ∈ S, (y i / Y - 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum]
    _ ≤ Y ^ S.card * 1 := by
        gcongr
        rw [Real.exp_le_one_iff, Finset.sum_sub_distrib, ← Finset.sum_div]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have : (∑ i ∈ S, y i) / Y ≤ S.card := by
          rw [div_le_iff₀ hY]; linarith
        linarith
    _ = _ := mul_one _

open Classical in
lemma card_NC {n t s l g : ℕ} (hn : n ≤ s * l) (ht : t ≤ s * g) (hg : 0 < g) (hl : 0 < l) {Y : ℝ}
    (hY : 0 < Y)
    (hYt : (g : ℝ) * ((∑ g ∈ Finset.range s, 2 * s * (s / max g 1 + 1) : ℕ) : ℝ) ≤ Y * t) :
    ((Finset.univ.filter fun h : Fin t → Fin n × Fin n => NC h).card : ℝ) ≤
      2 ^ (s ^ 3) * (Y * (l : ℝ) ^ 2) ^ t := by
  set K := ∑ g ∈ Finset.range s, 2 * s * (s / max g 1 + 1) with hK
  let τ : Fin t → Fin s := fun i => ⟨i / g, Nat.div_lt_of_lt_mul (by have := i.2; rw [mul_comm]; omega)⟩
  let κ : Fin n → Fin s := fun v => ⟨v / l, Nat.div_lt_of_lt_mul (by have := v.2; rw [mul_comm]; omega)⟩
  have hκ : ∀ {x y : Fin n}, κ x < κ y → x < y := by
    intro x y h
    by_contra h'
    exact absurd (Fin.lt_def.1 h) (not_lt.2 (Nat.div_le_div_right (Fin.le_def.1 (not_lt.1 h'))))
  have hτ : ∀ {x y : Fin t}, τ x < τ y → x < y := by
    intro x y h
    by_contra h'
    exact absurd (Fin.lt_def.1 h) (not_lt.2 (Nat.div_le_div_right (Fin.le_def.1 (not_lt.1 h'))))
  let good : Finset (Finset (Fin s × Fin s × Fin s)) := Finset.univ.filter fun O =>
    (∀ c ∈ O, c.2.1 ≤ c.2.2) ∧ ∀ c ∈ O, ∀ c' ∈ O, c.1 < c'.1 →
      ¬ (c.2.1 < c'.2.1 ∧ c'.2.1 < c.2.2 ∧ c.2.2 < c'.2.2)
  let ch : Finset (Fin s × Fin s × Fin s) → Fin t → Finset (Fin n × Fin n) := fun O i =>
    Finset.univ.filter fun xy => (τ i, κ xy.1, κ xy.2) ∈ O
  have hsub : (Finset.univ.filter fun h : Fin t → Fin n × Fin n => NC h) ⊆
      good.biUnion fun O => Fintype.piFinset (ch O) := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := (Finset.mem_filter.1 hh).2
    rw [Finset.mem_biUnion]
    refine ⟨Finset.univ.image fun i => (τ i, κ (h i).1, κ (h i).2), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro c hc
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        exact Fin.le_def.2 (Nat.div_le_div_right (Fin.le_def.1 (hh1 i).le))
      · intro c hc c' hc' hlt hcr
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
        exact hh2 i j (hτ hlt) ⟨hκ hcr.1, hκ hcr.2.1, hκ hcr.2.2⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hone : ∀ O ∈ good, ((Fintype.piFinset (ch O)).card : ℝ) ≤ (Y * (l : ℝ) ^ 2) ^ t := by
    intro O hO
    obtain ⟨hO1, hO2⟩ := (Finset.mem_filter.1 hO).2
    have hOK : O.card ≤ K := card_cells O hO1 hO2
    let y : Fin t → ℕ := fun i => (O.filter fun c => c.1 = τ i).card
    have hch : ∀ i, (ch O i).card ≤ y i * l ^ 2 := by
      intro i
      have e : y i * l ^ 2 =
          ((O.filter fun c => c.1 = τ i) ×ˢ (Finset.range l ×ˢ Finset.range l)).card := by
        simp [y, sq]
      rw [e]
      refine Finset.card_le_card_of_injOn
        (fun xy => ((τ i, κ xy.1, κ xy.2), ((xy.1 : ℕ) % l, (xy.2 : ℕ) % l))) ?_ ?_
      · intro xy hxy
        have := (Finset.mem_filter.1 (Finset.mem_coe.1 hxy)).2
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
          Finset.mem_range, Finset.mem_range]
        exact ⟨⟨this, rfl⟩, Nat.mod_lt _ hl, Nat.mod_lt _ hl⟩
      · rintro ⟨x, x'⟩ _ ⟨z, z'⟩ _ he
        simp only [Prod.mk.injEq, κ, Fin.mk.injEq, true_and] at he
        obtain ⟨⟨e1, e2⟩, e3, e4⟩ := he
        have a1 := Nat.div_add_mod (x : ℕ) l
        have a2 := Nat.div_add_mod (z : ℕ) l
        have a3 := Nat.div_add_mod (x' : ℕ) l
        have a4 := Nat.div_add_mod (z' : ℕ) l
        rw [e1, e3] at a1
        rw [e2, e4] at a3
        exact Prod.ext (Fin.ext (a1.symm.trans a2)) (Fin.ext (a3.symm.trans a4))
    have hsum : ∑ i, y i ≤ g * O.card := by
      have : ∑ i, y i = ∑ c ∈ O, (Finset.univ.filter fun i : Fin t => c.1 = τ i).card := by
        simp only [y, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [this, mul_comm]
      refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
      have : g = (Finset.range g).card := by simp
      conv_rhs => rw [this]
      refine Finset.card_le_card_of_injOn (fun i : Fin t => (i : ℕ) % g) ?_ ?_
      · intro i _
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.mod_lt _ hg
      · intro i hi j hj he
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
        have h3 : (i : ℕ) / g = (j : ℕ) / g := Fin.ext_iff.1 (h1.symm.trans h2)
        have a1 := Nat.div_add_mod (i : ℕ) g
        have a2 := Nat.div_add_mod (j : ℕ) g
        simp only at he
        rw [h3, he] at a1
        exact Fin.ext (a1.symm.trans a2)
    have hpr : ∏ i, (y i : ℝ) ≤ Y ^ t := by
      have := prod_le_pow Finset.univ (fun i => (y i : ℝ)) (fun i _ => Nat.cast_nonneg _) hY (by
        rw [Finset.card_univ, Fintype.card_fin]
        refine le_trans ?_ hYt
        have h1 : ((∑ i, y i : ℕ) : ℝ) ≤ ((g * O.card : ℕ) : ℝ) := by exact_mod_cast hsum
        push_cast at h1
        refine h1.trans ?_
        have : (O.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hOK
        gcongr)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ i, ((ch O i).card : ℝ) ≤ ∏ i, ((y i : ℝ) * (l : ℝ) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
          exact_mod_cast hch i
      _ = (∏ i, (y i : ℝ)) * ((l : ℝ) ^ 2) ^ t := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ Y ^ t * ((l : ℝ) ^ 2) ^ t := by gcongr
      _ = _ := (mul_pow _ _ _).symm
  have hgood : (good.card : ℝ) ≤ 2 ^ (s ^ 3) := by
    have h1 : good.card ≤ Fintype.card (Finset (Fin s × Fin s × Fin s)) := Finset.card_le_univ _
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : s * (s * s) = s ^ 3 := by ring
    rw [h2] at h1
    exact_mod_cast h1
  have h1 : ((Finset.univ.filter fun h : Fin t → Fin n × Fin n => NC h).card : ℝ) ≤
      ∑ O ∈ good, ((Fintype.piFinset (ch O)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ _ := h1
    _ ≤ ∑ O ∈ good, (Y * (l : ℝ) ^ 2) ^ t := Finset.sum_le_sum hone
    _ = good.card * (Y * (l : ℝ) ^ 2) ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-! ### Decreasing runs of an avoider -/

open Classical in
/-- The set of ascents (positions counted from 0). -/
noncomputable def Asc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range (n - 1)).filter fun i => ∃ h : i + 1 < n, σ ⟨i, by omega⟩ < σ ⟨i + 1, h⟩

open Classical in
/-- The number of permutations of `n` letters that avoid 13-24. -/
noncomputable def aTot (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ¬ Contains1324 σ).card

open Classical in
/-- Those with `m` ascents. -/
noncomputable def eM (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (Asc σ).card = m ∧ ¬ Contains1324 σ).card

section
variable {n : ℕ} (σ : Equiv.Perm (Fin n))

lemma Asc_subset : Asc σ ⊆ Finset.range (n - 1) := Finset.filter_subset _ _

lemma mem_Asc {i : ℕ} (h : i + 1 < n) : i ∈ Asc σ ↔ σ ⟨i, by omega⟩ < σ ⟨i + 1, h⟩ := by
  unfold Asc
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h' => h'.2.2, fun h' => ⟨by omega, h, h'⟩⟩

lemma gt_of_idx_eq {i j : ℕ} (hij : i < j) (hj : j < n) (h : idx (Asc σ) i = idx (Asc σ) j) :
    σ ⟨j, hj⟩ < σ ⟨i, by omega⟩ := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h1 := idx_succ (Asc σ) i
    have h' : idx (Asc σ) i = idx (Asc σ) (i + 1) := h
    have h2 : i ∉ Asc σ := by intro hi; rw [ite_eq_left hi] at h1; omega
    rw [mem_Asc σ hj, not_lt] at h2
    refine lt_of_le_of_ne h2 fun h3 => ?_
    have := σ.injective h3
    simp at this
  | succ j hj' ih =>
    have hij' : i < j := hj'
    have h1 := idx_succ (Asc σ) j
    have h0 := idx_mono (Asc σ) (le_of_lt hij')
    have h2 : j ∉ Asc σ := by intro hi; rw [ite_eq_left hi] at h1; omega
    rw [ite_eq_right h2] at h1
    have h3 := ih (by omega) (by omega)
    rw [mem_Asc σ hj, not_lt] at h2
    exact lt_of_le_of_lt h2 h3

/-- Number of the decreasing run that holds a value. -/
noncomputable def rn (v : Fin n) : ℕ := idx (Asc σ) (σ.symm v)

lemma rn_lt (v : Fin n) : rn σ v < (Asc σ).card + 1 := Nat.lt_succ_of_le (idx_le _ _)

lemma order_iff (x y : Fin n) :
    σ.symm x < σ.symm y ↔ rn σ x < rn σ y ∨ (rn σ x = rn σ y ∧ y < x) := by
  have key : ∀ x y : Fin n, σ.symm x < σ.symm y → rn σ x < rn σ y ∨ (rn σ x = rn σ y ∧ y < x) := by
    intro x y h
    have h1 := idx_mono (Asc σ) (Fin.le_def.1 h.le)
    rcases h1.lt_or_eq with h2 | h2
    · exact Or.inl h2
    · have := gt_of_idx_eq σ (Fin.lt_def.1 h) (σ.symm y).2 h2
      simp only [Fin.eta, Equiv.apply_symm_apply] at this
      exact Or.inr ⟨h2, this⟩
  refine ⟨key x y, fun h => ?_⟩
  rcases lt_trichotomy (σ.symm x) (σ.symm y) with h1 | h1 | h1
  · exact h1
  · have := σ.symm.injective h1
    subst this
    simp at h
  · rcases key y x h1 with h2 | h2 <;> rcases h with h | h
    · omega
    · omega
    · omega
    · exact absurd h.2 (not_lt.2 h2.2.le)

end

lemma rn_injective {n : ℕ} : Function.Injective (rn (n := n)) := by
  intro σ ρ h
  have h1 : ∀ x y, σ.symm x < σ.symm y ↔ ρ.symm x < ρ.symm y := by
    intro x y; rw [order_iff, order_iff, h]
  have h2 : StrictMono fun i => ρ.symm (σ i) := by
    intro i j hij
    rw [← h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hij
  have h3 : (fun i => ρ.symm (σ i)) = id := by
    refine (h2.range_inj_of_wellFoundedLT strictMono_id).1 ?_
    rw [Set.range_id]
    exact ((σ.trans ρ.symm).surjective).range_eq
  ext1 i
  have := congrFun h3 i
  simp only [id] at this
  rw [Equiv.symm_apply_eq] at this
  exact this

/-- The run numbers as a map into `Fin (m + 1)`. -/
noncomputable def rnF (m : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → Fin (m + 1) :=
  fun v => Fin.ofNat (m + 1) (rn σ v)

lemma rnF_val {m n : ℕ} {σ : Equiv.Perm (Fin n)} (h : (Asc σ).card = m) (v : Fin n) :
    ((rnF m σ v : Fin (m + 1)) : ℕ) = rn σ v := by
  have := rn_lt σ v
  exact Nat.mod_eq_of_lt (by omega)

lemma rnF_inj {m n : ℕ} {σ ρ : Equiv.Perm (Fin n)} (h : (Asc σ).card = m) (h' : (Asc ρ).card = m)
    (he : rnF m σ = rnF m ρ) : σ = ρ := by
  refine rn_injective (funext fun v => ?_)
  rw [← rnF_val h, ← rnF_val h', he]

lemma eM_le (n m : ℕ) : eM n m ≤ (m + 1) ^ n := by
  classical
  unfold eM
  have e : (m + 1) ^ n = (Finset.univ : Finset (Fin n → Fin (m + 1))).card := by simp
  rw [e]
  refine Finset.card_le_card_of_injOn (rnF m) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro σ hσ ρ hρ he
  exact rnF_inj (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2.1
    (Finset.mem_filter.1 (Finset.mem_coe.1 hρ)).2.1 he

/-- Maps with prescribed values, different ones, at `2t` places. -/
lemma card_prescribed {n M t : ℕ} (h : Fin t → Fin n × Fin n) :
    (Finset.univ.filter fun f : Fin n → Fin M =>
      ∀ i, (f (h i).1 : ℕ) = 2 * i ∧ (f (h i).2 : ℕ) = 2 * i + 1).card ≤ M ^ (n - 2 * t) := by
  classical
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun f : Fin n → Fin M =>
      ∀ i, (f (h i).1 : ℕ) = 2 * i ∧ (f (h i).2 : ℕ) = 2 * i + 1) with h0 | ⟨f0, hf0⟩
  · rw [h0]; simp
  have hf := (Finset.mem_filter.1 hf0).2
  let T : Finset (Fin n) := (Finset.univ.image fun i => (h i).1) ∪ Finset.univ.image fun i => (h i).2
  have hT : T.card = 2 * t := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp; ring
    · intro i j hij
      have h1 := (hf i).2; have h2 := (hf j).2
      simp only at hij
      rw [hij] at h1; exact Fin.ext (by omega)
    · intro i j hij
      have h1 := (hf i).1; have h2 := (hf j).1
      simp only at hij
      rw [hij] at h1; exact Fin.ext (by omega)
    · rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hy
      have h1 := (hf i).1; have h2 := (hf j).2
      rw [hj] at h2; omega
  have e : M ^ (n - 2 * t) = (Finset.univ : Finset ({x // x ∈ Tᶜ} → Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
      Fintype.card_fin, hT]
  rw [e]
  refine Finset.card_le_card_of_injOn (fun f x => f x.1)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro f hf' g hg he
  have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hf')).2
  have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
  funext x
  by_cases hx : x ∈ T
  · rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Fin.ext ((h1 i).1.trans (h2 i).1.symm)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Fin.ext ((h1 i).2.trans (h2 i).2.symm)
  · exact congrFun he ⟨x, Finset.mem_compl.2 hx⟩

open Classical in
lemma eM_le_NC {n m t : ℕ} (ht : 2 * t ≤ m + 1) :
    eM n m ≤ (Finset.univ.filter fun h : Fin t → Fin n × Fin n => NC h).card *
      (m + 1) ^ (n - 2 * t) := by
  unfold eM
  have hsub : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      (Asc σ).card = m ∧ ¬ Contains1324 σ).image (rnF m) ⊆
      (Finset.univ.filter fun h : Fin t → Fin n × Fin n => NC h).biUnion fun h =>
        Finset.univ.filter fun f : Fin n → Fin (m + 1) =>
          ∀ i, (f (h i).1 : ℕ) = 2 * i ∧ (f (h i).2 : ℕ) = 2 * i + 1 := by
    intro f hf
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨hm, hav⟩ := (Finset.mem_filter.1 hσ).2
    have hex : ∀ i : Fin t, ∃ p ∈ Asc σ, p < n - 1 ∧ idx (Asc σ) p = 2 * i ∧
        idx (Asc σ) (p + 1) = 2 * i + 1 := fun i =>
      exists_step (Asc_subset σ) (by have := i.2; omega)
    choose p hp1 hp2 hp3 hp4 using hex
    have hpn : ∀ i, p i + 1 < n := fun i => by have := hp2 i; omega
    have hlt : ∀ i j : Fin t, i < j → p i + 1 < p j := by
      intro i j hij
      by_contra h'
      have h1 := idx_mono (Asc σ) (not_lt.1 h')
      rw [hp3, hp4] at h1
      have := Fin.lt_def.1 hij
      omega
    rw [Finset.mem_biUnion]
    refine ⟨fun i => (σ ⟨p i, by have := hpn i; omega⟩, σ ⟨p i + 1, hpn i⟩), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => (mem_Asc σ (hpn i)).1 (hp1 i), ?_⟩
      intro i j hij hcr
      exact hav ⟨p i, p j, hlt i j hij, hpn j, hcr⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ⟨?_, ?_⟩⟩
      · rw [rnF_val hm, rn, Equiv.symm_apply_apply]; exact hp3 i
      · rw [rnF_val hm, rn, Equiv.symm_apply_apply]; exact hp4 i
  rw [← Finset.card_image_of_injOn (f := rnF m) (fun σ hσ ρ hρ he =>
    rnF_inj (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2.1
      (Finset.mem_filter.1 (Finset.mem_coe.1 hρ)).2.1 he)]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_card_nsmul _ _ _ fun h _ => card_prescribed h

lemma aTot_eq_sum {n : ℕ} (hn : 1 ≤ n) : aTot n = ∑ m ∈ Finset.range n, eM n m := by
  classical
  unfold aTot eM
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => (Asc σ).card) (t := Finset.range n) (by
    intro σ _
    have := Finset.card_le_card (Asc_subset σ)
    rw [Finset.card_range] at this
    simp only [Finset.coe_range, Set.mem_Iio]
    omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun σ _ => and_comm)

/-- The total is the sum of the refined numbers. -/
lemma aTot_eq_sum_a {n : ℕ} (hn : 1 ≤ n) : aTot n = ∑ k ∈ Finset.range n, a n k := by
  classical
  unfold aTot a
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => (Des σ).card) (t := Finset.range n) (by
    intro σ _
    have := Finset.card_le_card (Des_subset σ)
    rw [Finset.card_range] at this
    simp only [Finset.coe_range, Set.mem_Iio]
    omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun σ _ => and_comm)

end DS
