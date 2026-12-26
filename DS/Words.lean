module

public import DS.Defs

@[expose] public section

namespace DS

/-! ### Definitions of the paper -/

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

/-! ### Words -/

/-- The word contains the subsequence `i j i j` with `i < j`. -/
def HasIJIJ {n r : ℕ} (w : Fin n → Fin r) : Prop :=
  ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ w a = w c ∧ w b = w d ∧ w a < w b

/-- Every letter is used, some `i + 1` comes before some `i`, and there is no `ijij`, `i < j`. -/
def Valid {n r : ℕ} (w : Fin n → Fin r) : Prop :=
  Function.Surjective w ∧
  (∀ (i : ℕ) (h : i + 1 < r), ∃ a b : Fin n, a < b ∧ w a = ⟨i + 1, h⟩ ∧ w b = ⟨i, by omega⟩) ∧
  ¬ HasIJIJ w

/-- No two adjacent letters are equal. -/
def Reduced {n r : ℕ} (w : Fin n → Fin r) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n), w ⟨i, by omega⟩ ≠ w ⟨i + 1, h⟩

open Classical in
/-- `A r L`: the number of reduced valid words of length `L` over `r` letters. -/
noncomputable def A (r L : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin L → Fin r => Reduced u ∧ Valid u).card

/-! ### Counting steps -/

/-- The number of elements of `D` below `i`. -/
def idx (D : Finset ℕ) (i : ℕ) : ℕ := (D.filter (· < i)).card

lemma idx_zero (D : Finset ℕ) : idx D 0 = 0 := by simp [idx]

lemma idx_succ (D : Finset ℕ) (i : ℕ) : idx D (i + 1) = idx D i + if i ∈ D then 1 else 0 := by
  unfold idx
  split_ifs with h
  · have : D.filter (· < i + 1) = insert i (D.filter (· < i)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x = i
        · exact Or.inl hx
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · have : D.filter (· < i + 1) = D.filter (· < i) := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra hx
        exact h ((show x = i by omega) ▸ h1)
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [this, add_zero]

lemma idx_mono (D : Finset ℕ) {i j : ℕ} (h : i ≤ j) : idx D i ≤ idx D j :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hx => lt_of_lt_of_le hx h)

lemma idx_le (D : Finset ℕ) (i : ℕ) : idx D i ≤ D.card := Finset.card_filter_le _ _

lemma idx_top {D : Finset ℕ} {m : ℕ} (hD : D ⊆ Finset.range m) : idx D m = D.card := by
  unfold idx
  rw [Finset.filter_true_of_mem fun x hx => Finset.mem_range.1 (hD hx)]

/-- Every step is taken. -/
lemma exists_step {D : Finset ℕ} {m : ℕ} (hD : D ⊆ Finset.range m) {c : ℕ} (hc : c + 1 ≤ D.card) :
    ∃ i ∈ D, i < m ∧ idx D i = c ∧ idx D (i + 1) = c + 1 := by
  have hex : ∃ i, c + 1 ≤ idx D i := ⟨m, by rwa [idx_top hD]⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0, idx_zero] at h1; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 : ¬ c + 1 ≤ idx D i := Nat.find_min hex (by omega)
  rw [hi, Nat.succ_eq_add_one, idx_succ] at h1
  have hiD : i ∈ D := by by_contra h; rw [ite_eq_right h] at h1; omega
  rw [ite_eq_left hiD] at h1
  refine ⟨i, hiD, Finset.mem_range.1 (hD hiD), by omega, ?_⟩
  rw [idx_succ, ite_eq_left hiD]; omega

lemma exists_idx {D : Finset ℕ} {m : ℕ} (hD : D ⊆ Finset.range m) {c : ℕ} (hc : c ≤ D.card) :
    ∃ i ≤ m, idx D i = c := by
  cases c with
  | zero => exact ⟨0, Nat.zero_le _, idx_zero D⟩
  | succ c =>
    obtain ⟨i, -, him, -, h⟩ := exists_step hD hc
    exact ⟨i + 1, him, h⟩

/-! ### Permutations and words -/

section perm
variable {n : ℕ} (σ : Equiv.Perm (Fin n))

lemma Des_subset : Des σ ⊆ Finset.range (n - 1) := Finset.filter_subset _ _

lemma mem_Des {i : ℕ} (h : i + 1 < n) : i ∈ Des σ ↔ σ ⟨i + 1, h⟩ < σ ⟨i, by omega⟩ := by
  unfold Des
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h' => h'.2.2, fun h' => ⟨by omega, h, h'⟩⟩

lemma lt_of_idx_eq {i j : ℕ} (hij : i < j) (hj : j < n) (h : idx (Des σ) i = idx (Des σ) j) :
    σ ⟨i, by omega⟩ < σ ⟨j, hj⟩ := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h1 := idx_succ (Des σ) i
    have h' : idx (Des σ) i = idx (Des σ) (i + 1) := h
    have h2 : i ∉ Des σ := by intro hi; rw [ite_eq_left hi] at h1; omega
    rw [mem_Des σ hj, not_lt] at h2
    refine lt_of_le_of_ne h2 fun h3 => ?_
    have := σ.injective h3
    simp at this
  | succ j hj' ih =>
    have hij' : i < j := hj'
    have h1 := idx_succ (Des σ) j
    have h0 := idx_mono (Des σ) (le_of_lt hij')
    have h2 : j ∉ Des σ := by intro hi; rw [ite_eq_left hi] at h1; omega
    rw [ite_eq_right h2] at h1
    have h3 := ih (by omega) (by omega)
    rw [mem_Des σ hj, not_lt] at h2
    exact lt_of_lt_of_le h3 h2

/-- The letter at the value `σ i` is the number of the run of position `i`. -/
def IsWord {r : ℕ} (w : Fin n → Fin r) : Prop :=
  ∀ i : Fin n, ((w (σ i) : Fin r) : ℕ) = idx (Des σ) i

variable {σ}

lemma IsWord.adjacent {r : ℕ} {w : Fin n → Fin r} (hw : IsWord σ w) {x y : Fin n} (hxy : x < y)
    (hl : w x = w y) (hbetween : ∀ v, x < v → v < y → w v ≠ w x) :
    ((σ.symm x : Fin n) : ℕ) + 1 = (σ.symm y : Fin n) := by
  have hx := hw (σ.symm x)
  have hy := hw (σ.symm y)
  rw [Equiv.apply_symm_apply] at hx hy
  have hlt : ((σ.symm x : Fin n) : ℕ) < (σ.symm y : Fin n) := by
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with h | h
    · have := lt_of_idx_eq σ h (σ.symm x).2 (by rw [← hx, ← hy, hl])
      simp only [Fin.eta, Equiv.apply_symm_apply] at this
      exact absurd this (not_lt.2 hxy.le)
    · have := σ.symm.injective (Fin.ext h)
      exact absurd this.symm (ne_of_lt hxy)
  by_contra hne
  have hlt' : ((σ.symm x : Fin n) : ℕ) + 1 < (σ.symm y : Fin n) := by omega
  have hpn : ((σ.symm x : Fin n) : ℕ) + 1 < n := hlt'.trans (σ.symm y).2
  have e1 := idx_mono (Des σ) (Nat.le_succ ((σ.symm x : Fin n) : ℕ))
  have e2 := idx_mono (Des σ) hlt'.le
  have e3 : idx (Des σ) (σ.symm x : Fin n) = idx (Des σ) (σ.symm y : Fin n) := by
    rw [← hx, ← hy, hl]
  have e4 : idx (Des σ) (((σ.symm x : Fin n) : ℕ) + 1) = idx (Des σ) (σ.symm x : Fin n) := by
    simp only [Nat.succ_eq_add_one] at e1; omega
  have h1 := lt_of_idx_eq σ (Nat.lt_succ_self _) hpn e4.symm
  have h2 := lt_of_idx_eq σ hlt' (σ.symm y).2 (by rw [e4, e3])
  simp only [Fin.eta, Equiv.apply_symm_apply] at h1 h2
  refine hbetween _ h1 h2 (Fin.ext ?_)
  rw [hw, hx]
  exact e4

lemma contains_iff {r : ℕ} {w : Fin n → Fin r} (hw : IsWord σ w) :
    Contains1324 σ ↔ HasIJIJ w := by
  classical
  constructor
  · rintro ⟨i, j, hij, hj, h1, h2, h3⟩
    have e1 : i ∉ Des σ := by rw [mem_Des σ (by omega)]; exact not_lt.2 (h1.trans h2).le
    have e2 : j ∉ Des σ := by rw [mem_Des σ hj]; exact not_lt.2 (h2.trans h3).le
    have s1 := idx_succ (Des σ) i
    have s2 := idx_succ (Des σ) j
    rw [ite_eq_right e1, add_zero] at s1
    rw [ite_eq_right e2, add_zero] at s2
    refine ⟨_, _, _, _, h1, h2, h3, Fin.ext ?_, Fin.ext ?_, Fin.lt_def.2 ?_⟩
    · rw [hw, hw]; exact s1.symm
    · rw [hw, hw]; exact s2.symm
    · rw [hw, hw]
      refine lt_of_le_of_ne (idx_mono _ (by simp only; omega)) fun h => ?_
      have := lt_of_idx_eq σ hij (by omega) (by rw [s1]; exact h)
      exact absurd this (not_lt.2 h2.le)
  · rintro ⟨x, y, z, t, hxy, hyz, hzt, hxz, hyt, hlt⟩
    -- the last `i` before `y` and the first after it
    obtain ⟨x', hx'm, hx'⟩ := Finset.exists_max_image
      (Finset.univ.filter fun v => v < y ∧ w v = w x) id ⟨x, by simp [hxy]⟩
    obtain ⟨z', hz'm, hz'⟩ := Finset.exists_min_image
      (Finset.univ.filter fun v => y < v ∧ w v = w x) id ⟨z, by simp [hyz, hxz]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, and_imp] at hx'm hx' hz'm hz'
    have hz'z : z' ≤ z := hz' z hyz hxz.symm
    -- the last `j` before `z'` and the first after it
    obtain ⟨y', hy'm, hy'⟩ := Finset.exists_max_image
      (Finset.univ.filter fun v => v < z' ∧ w v = w y) id ⟨y, by simp [hz'm.1]⟩
    obtain ⟨t', ht'm, ht'⟩ := Finset.exists_min_image
      (Finset.univ.filter fun v => z' < v ∧ w v = w y) id
      ⟨t, by simp [lt_of_le_of_lt hz'z hzt, hyt]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, and_imp] at hy'm hy' ht'm ht'
    have hyy' : y ≤ y' := hy' y hz'm.1 rfl
    have hx'y' : x' < y' := lt_of_lt_of_le hx'm.1 hyy'
    have a1 := hw.adjacent (hx'y'.trans hy'm.1) (hx'm.2.trans hz'm.2.symm) (by
      intro v hv1 hv2 hv
      rw [hx'm.2] at hv
      rcases lt_trichotomy v y with h | h | h
      · exact absurd (hx' v h hv) (not_le.2 hv1)
      · rw [h] at hv; exact absurd hv.symm (ne_of_lt hlt)
      · exact absurd (hz' v h hv) (not_le.2 hv2))
    have a2 := hw.adjacent (hy'm.1.trans ht'm.1) (hy'm.2.trans ht'm.2.symm) (by
      intro v hv1 hv2 hv
      rw [hy'm.2] at hv
      rcases lt_trichotomy v z' with h | h | h
      · exact absurd (hy' v h hv) (not_le.2 hv1)
      · rw [h, hz'm.2] at hv; exact absurd hv (ne_of_lt hlt)
      · exact absurd (ht' v h hv) (not_le.2 hv2))
    have a3 : ((σ.symm x' : Fin n) : ℕ) + 1 < (σ.symm y' : Fin n) := by
      rw [a1]
      by_contra hc
      have := idx_mono (Des σ) (not_lt.1 hc)
      rw [← hw, ← hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hz'm.2, hy'm.2] at this
      exact absurd hlt (not_lt.2 this)
    have b1 : (⟨((σ.symm x' : Fin n) : ℕ) + 1, by have := (σ.symm z').2; omega⟩ : Fin n) = σ.symm z' :=
      Fin.ext a1
    have b2 : (⟨((σ.symm y' : Fin n) : ℕ) + 1, by have := (σ.symm t').2; omega⟩ : Fin n) = σ.symm t' :=
      Fin.ext a2
    refine ⟨(σ.symm x' : Fin n), (σ.symm y' : Fin n), a3, by have := (σ.symm t').2; omega, ?_, ?_, ?_⟩
    · simpa using hx'y'
    · rw [b1]; simpa using hy'm.1
    · rw [b1, b2]; simpa using ht'm.1
end perm

open Classical in
/-- The word of a permutation. -/
noncomputable def wordOf (k : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → Fin (k + 1) :=
  fun v => Fin.ofNat (k + 1) (idx (Des σ) (σ.symm v))

lemma isWord_wordOf {k n : ℕ} {σ : Equiv.Perm (Fin n)} (h : (Des σ).card = k) :
    IsWord σ (wordOf k σ) := by
  intro i
  have := idx_le (Des σ) i
  simp only [wordOf, Equiv.symm_apply_apply, Fin.ofNat]
  exact Nat.mod_eq_of_lt (by omega)

lemma valid_wordOf {k n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} (h : (Des σ).card = k)
    (hc : ¬ Contains1324 σ) : Valid (wordOf k σ) := by
  have hw := isWord_wordOf h
  refine ⟨fun c => ?_, fun c hck => ?_, fun h' => hc ((contains_iff hw).2 h')⟩
  · obtain ⟨i, hi, hic⟩ := exists_idx (Des_subset σ) (c := c) (by have := c.2; omega)
    exact ⟨σ ⟨i, by omega⟩, Fin.ext (by rw [hw]; exact hic)⟩
  · obtain ⟨i, hiD, him, h1, h2⟩ := exists_step (Des_subset σ) (c := c) (by omega)
    have hin : i + 1 < n := by omega
    exact ⟨σ ⟨i + 1, hin⟩, σ ⟨i, by omega⟩, (mem_Des σ hin).1 hiD,
      Fin.ext (by rw [hw]; exact h2), Fin.ext (by rw [hw]; exact h1)⟩

lemma isWord_sort {k n : ℕ} {w : Fin n → Fin (k + 1)} (hv : Valid w) :
    IsWord (Tuple.sort w) w := by
  obtain ⟨hs, hb, -⟩ := hv
  set σ := Tuple.sort w with hσ
  obtain ⟨hmono, hst0⟩ := Tuple.eq_sort_iff.1 hσ
  have hst : ∀ i j, i < j → w (σ i) = w (σ j) → σ i < σ j := fun i j hij h =>
    lt_of_le_of_ne (hst0 hij.le h) (σ.injective.ne hij.ne)
  have key : ∀ i (hi : i < n), ((w (σ ⟨i, hi⟩) : Fin (k + 1)) : ℕ) = idx (Des σ) i := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨v, hv⟩ := hs 0
      have h1 : (w ∘ σ) ⟨0, hi⟩ ≤ (w ∘ σ) (σ.symm v) := hmono (Fin.le_def.2 (Nat.zero_le _))
      simp only [Function.comp_apply, Equiv.apply_symm_apply, hv] at h1
      rw [idx_zero]
      have := Fin.le_def.1 h1
      simpa using this
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hle : (w ∘ σ) ⟨i, by omega⟩ ≤ (w ∘ σ) ⟨i + 1, hi⟩ := hmono (Fin.le_def.2 (Nat.le_succ _))
      simp only [Function.comp_apply] at hle
      rw [idx_succ, ← h1]
      rcases eq_or_lt_of_le hle with he | hl
      · have := hst ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.lt_def.2 (Nat.lt_succ_self _)) he
        rw [ite_eq_right (by rw [mem_Des σ hi]; exact not_lt.2 this.le), ← he, add_zero]
      · set c := w (σ ⟨i, by omega⟩) with hcdef
        have hl' := Fin.lt_def.1 hl
        have hck : (c : ℕ) + 1 < k + 1 := lt_of_le_of_lt hl' (w (σ ⟨i + 1, hi⟩)).2
        have hstep : ((w (σ ⟨i + 1, hi⟩) : Fin (k + 1)) : ℕ) = c + 1 := by
          obtain ⟨v, hv⟩ := hs ⟨c + 1, hck⟩
          by_contra hne
          have g1 : ¬ σ.symm v ≤ ⟨i, by omega⟩ := by
            intro h
            have := Fin.le_def.1 (hmono h)
            simp only [Function.comp_apply, Equiv.apply_symm_apply, hv] at this
            omega
          have g2 : ¬ (⟨i + 1, hi⟩ : Fin n) ≤ σ.symm v := by
            intro h
            have := Fin.le_def.1 (hmono h)
            simp only [Function.comp_apply, Equiv.apply_symm_apply, hv] at this
            omega
          rw [Fin.le_def] at g1 g2
          simp only at g1 g2
          omega
        obtain ⟨x, y, hxy, hx, hy⟩ := hb c hck
        have g1 : σ ⟨i + 1, hi⟩ ≤ x := by
          have hx' : w (σ (σ.symm x)) = w (σ ⟨i + 1, hi⟩) := by
            rw [Equiv.apply_symm_apply, hx]; exact Fin.ext hstep.symm
          rcases lt_trichotomy (⟨i + 1, hi⟩ : Fin n) (σ.symm x) with h | h | h
          · have := hst _ _ h hx'.symm
            rw [Equiv.apply_symm_apply] at this
            exact this.le
          · rw [h, Equiv.apply_symm_apply]
          · exfalso
            have h2 : σ.symm x ≤ ⟨i, by omega⟩ := Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 h))
            have := Fin.le_def.1 (hmono h2)
            simp only [Function.comp_apply, hx'] at this
            omega
        have g2 : y ≤ σ ⟨i, by omega⟩ := by
          have hy' : w (σ (σ.symm y)) = w (σ ⟨i, by omega⟩) := by
            rw [Equiv.apply_symm_apply, hy]
          rcases lt_trichotomy (σ.symm y) (⟨i, by omega⟩ : Fin n) with h | h | h
          · have := hst _ _ h hy'
            rw [Equiv.apply_symm_apply] at this
            exact this.le
          · rw [← h, Equiv.apply_symm_apply]
          · exfalso
            have h2 : (⟨i + 1, hi⟩ : Fin n) ≤ σ.symm y := Fin.le_def.2 (Fin.lt_def.1 h)
            have := Fin.le_def.1 (hmono h2)
            simp only [Function.comp_apply, hy'] at this
            omega
        rw [ite_eq_left ((mem_Des σ hi).2 (lt_of_le_of_lt g1 (lt_of_lt_of_le hxy g2))), hstep]
  exact fun i => key i i.2

/-- Avoiders with `k` descents and valid words over `k + 1` letters. -/
lemma a_eq_card_words {n k : ℕ} (hn : 1 ≤ n) [DecidablePred fun w : Fin n → Fin (k + 1) => Valid w] :
    a n k = (Finset.univ.filter fun w : Fin n → Fin (k + 1) => Valid w).card := by
  classical
  unfold a
  refine Finset.card_nbij' (wordOf k) (fun w => Tuple.sort w) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    exact valid_wordOf hn hσ.1 hσ.2
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    have h := isWord_sort hw
    refine ⟨?_, fun hc => hw.2.2 ((contains_iff h).1 hc)⟩
    have h1 := h ⟨n - 1, by omega⟩
    rw [idx_top (Des_subset _)] at h1
    rw [← h1]
    obtain ⟨v, hv⟩ := hw.1 (Fin.last k)
    have h2 := Fin.le_def.1 ((Tuple.monotone_sort w) (show (Tuple.sort w).symm v ≤ ⟨n - 1, by omega⟩ from
      Fin.le_def.2 (by have := ((Tuple.sort w).symm v).2; simp only; omega)))
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hv, Fin.val_last] at h2
    have h3 := (w ((Tuple.sort w) ⟨n - 1, by omega⟩)).2
    omega
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hσ
    have h := isWord_wordOf hσ.1
    refine (Tuple.eq_sort_iff.2 ⟨fun i j hij => ?_, fun i j hij he => ?_⟩).symm
    · simp only [Function.comp_apply, Fin.le_def, h i, h j]
      exact idx_mono _ hij
    · have := congrArg Fin.val he
      rw [h, h] at this
      rcases eq_or_lt_of_le hij with h' | h'
      · rw [h']
      · exact (lt_of_idx_eq σ h' j.2 this).le
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
    have h := isWord_sort hw
    funext v
    have h1 := h ((Tuple.sort w).symm v)
    rw [Equiv.apply_symm_apply] at h1
    refine Fin.ext ?_
    simp only [wordOf, Fin.ofNat]
    rw [← h1]
    exact Nat.mod_eq_of_lt (w v).2

/-! ### Contracting constant blocks -/

open Classical in
/-- The places where the word changes. -/
noncomputable def brk {m r : ℕ} (w : Fin (m + 1) → Fin r) : Finset ℕ :=
  (Finset.range m).filter fun i => ∃ h : i < m, w ⟨i, by omega⟩ ≠ w ⟨i + 1, by omega⟩

lemma valid_comp_iff {n L r : ℕ} {π : Fin n → Fin L} (hm : Monotone π) (hs : Function.Surjective π)
    (u : Fin L → Fin r) : Valid (u ∘ π) ↔ Valid u := by
  have hlt : ∀ {x y}, π x < π y → x < y := fun h => hm.reflect_lt h
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Function.Surjective.of_comp h1, fun i hi => ?_, fun ⟨x, y, z, t, h⟩ => h3 ?_⟩
    · obtain ⟨x, y, hxy, hx, hy⟩ := h2 i hi
      refine ⟨π x, π y, lt_of_le_of_ne (hm hxy.le) fun h => ?_, hx, hy⟩
      simp only [Function.comp_apply] at hx hy
      rw [h, hy] at hx
      simp at hx
    · obtain ⟨x', rfl⟩ := hs x
      obtain ⟨y', rfl⟩ := hs y
      obtain ⟨z', rfl⟩ := hs z
      obtain ⟨t', rfl⟩ := hs t
      exact ⟨x', y', z', t', hlt h.1, hlt h.2.1, hlt h.2.2.1, h.2.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1.comp hs, fun i hi => ?_, fun ⟨x, y, z, t, hxy, hyz, hzt, hxz, hyt, hl⟩ => h3 ?_⟩
    · obtain ⟨x, y, hxy, hx, hy⟩ := h2 i hi
      obtain ⟨x', rfl⟩ := hs x
      obtain ⟨y', rfl⟩ := hs y
      exact ⟨x', y', hlt hxy, hx, hy⟩
    · simp only [Function.comp_apply] at hxz hyt hl
      refine ⟨π x, π y, π z, π t, lt_of_le_of_ne (hm hxy.le) fun h => ?_,
        lt_of_le_of_ne (hm hyz.le) fun h => ?_, lt_of_le_of_ne (hm hzt.le) fun h => ?_, hxz, hyt, hl⟩
      · rw [h] at hl; exact lt_irrefl _ hl
      · rw [h, ← hxz] at hl; exact lt_irrefl _ hl
      · rw [hxz, h, ← hyt] at hl; exact lt_irrefl _ hl

/-- The block of a position. -/
def blk {m : ℕ} (D : Finset ℕ) (i : Fin (m + 1)) : Fin (D.card + 1) :=
  ⟨idx D i, Nat.lt_succ_of_le (idx_le D i)⟩

lemma blk_mono {m : ℕ} (D : Finset ℕ) : Monotone (blk (m := m) D) := fun _ _ h =>
  Fin.le_def.2 (idx_mono D h)

lemma blk_surj {m : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range m) :
    Function.Surjective (blk (m := m) D) := by
  intro c
  obtain ⟨i, hi, h⟩ := exists_idx hD (Nat.lt_succ_iff.1 c.2)
  exact ⟨⟨i, by omega⟩, Fin.ext h⟩

lemma eq_of_idx_eq {m r : ℕ} (w : Fin (m + 1) → Fin r) {i j : ℕ} (hij : i ≤ j) (hj : j < m + 1)
    (h : idx (brk w) i = idx (brk w) j) : w ⟨i, by omega⟩ = w ⟨j, hj⟩ := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h1 := idx_succ (brk w) j
    have h0 := idx_mono (brk w) hij
    have h2 : j ∉ brk w := by intro hi; rw [ite_eq_left hi] at h1; omega
    rw [ite_eq_right h2] at h1
    rw [ih (by omega) (by omega)]
    by_contra hne
    exact h2 (by unfold brk; rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by omega, hne⟩)

lemma brk_comp {m r : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range m) {u : Fin (D.card + 1) → Fin r}
    (hu : Reduced u) : brk (u ∘ blk (m := m) D) = D := by
  ext i
  unfold brk
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_contra hi
    apply h3
    have : blk (m := m) D ⟨i, by omega⟩ = blk (m := m) D ⟨i + 1, by omega⟩ := by
      refine Fin.ext ?_
      simp only [blk]
      rw [idx_succ, ite_eq_right hi, add_zero]
    exact congrArg u this
  · intro hi
    have him := Finset.mem_range.1 (hD hi)
    refine ⟨him, him, ?_⟩
    have h1 : idx D (i + 1) = idx D i + 1 := by rw [idx_succ, ite_eq_left hi]
    have h2 := idx_le D (i + 1)
    have := hu (idx D i) (by omega)
    simp only [Function.comp_apply, blk, h1]
    exact this

lemma card_fiber {m r : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range m)
    [DecidablePred fun w : Fin (m + 1) → Fin r => Valid w ∧ brk w = D] :
    (Finset.univ.filter fun w : Fin (m + 1) → Fin r => Valid w ∧ brk w = D).card
      = A r (D.card + 1) := by
  classical
  unfold A
  symm
  refine Finset.card_bij (fun u _ => u ∘ blk (m := m) D) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨(valid_comp_iff (blk_mono D) (blk_surj hD) u).2 hu.2, brk_comp hD hu.1⟩
  · intro u _ u' _ h
    exact (blk_surj hD).injective_comp_right h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hv, rfl⟩ := hw
    obtain ⟨s, hs⟩ := (blk_surj hD).hasRightInverse
    have hfac : (w ∘ s) ∘ blk (m := m) (brk w) = w := by
      funext i
      simp only [Function.comp_apply]
      have h1 := congrArg Fin.val (hs (blk (brk w) i))
      simp only [blk] at h1
      rcases le_total (s (blk (brk w) i)) i with h | h
      · exact eq_of_idx_eq w (Fin.le_def.1 h) i.2 h1
      · exact (eq_of_idx_eq w (Fin.le_def.1 h) (s (blk (brk w) i)).2 h1.symm).symm
    have hred : Reduced (w ∘ s) := by
      intro c hc
      obtain ⟨i, hiD, him, h1, h2⟩ := exists_step hD (c := c) (by omega)
      have hne : w ⟨i, by omega⟩ ≠ w ⟨i + 1, by omega⟩ := by
        unfold brk at hiD
        rw [Finset.mem_filter] at hiD
        exact hiD.2.2
      have e1 : blk (m := m) (brk w) ⟨i, by omega⟩ = ⟨c, by omega⟩ := Fin.ext h1
      have e2 : blk (m := m) (brk w) ⟨i + 1, by omega⟩ = ⟨c + 1, hc⟩ := Fin.ext h2
      rw [← e1, ← e2]
      have g1 := congrFun hfac ⟨i, by omega⟩
      have g2 := congrFun hfac ⟨i + 1, by omega⟩
      simp only [Function.comp_apply] at g1 g2 ⊢
      rw [g1, g2]
      exact hne
    refine ⟨w ∘ s, ?_, hfac⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hred, (valid_comp_iff (blk_mono (brk w)) (blk_surj hD) (w ∘ s)).1 ?_⟩
    rw [hfac]; exact hv

/-- The counting formula with all lengths. -/
lemma a_eq_sum (m k : ℕ) :
    a (m + 1) k = ∑ l ∈ Finset.range (m + 1), m.choose l * A (k + 1) (l + 1) := by
  classical
  rw [a_eq_card_words (Nat.succ_pos m),
    Finset.card_eq_sum_card_fiberwise (f := brk) (t := (Finset.range m).powerset)
      (fun w _ => by
        rw [Finset.mem_coe, Finset.mem_powerset]; unfold brk; exact Finset.filter_subset _ _)]
  have : ∀ D ∈ (Finset.range m).powerset,
      ((Finset.univ.filter fun w : Fin (m + 1) → Fin (k + 1) => Valid w).filter
        fun w => brk w = D).card = A (k + 1) (D.card + 1) := by
    intro D hD
    rw [Finset.filter_filter]
    exact card_fiber (Finset.mem_powerset.1 hD)
  rw [Finset.sum_congr rfl this,
    Finset.sum_powerset_apply_card (fun l => A (k + 1) (l + 1)), Finset.card_range]
  simp

end DS
