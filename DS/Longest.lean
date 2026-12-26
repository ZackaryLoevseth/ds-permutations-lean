module

public import DS.Words

@[expose] public section

namespace DS

/-! ### Davenport–Schinzel sequences of order three -/

/-- `u 0, …, u (M-1)` is a Davenport–Schinzel sequence of order 3: no two adjacent letters are
equal and there is no `x y x y x` with `x ≠ y`. -/
def IsDS {α : Type*} (u : ℕ → α) (M : ℕ) : Prop :=
  (∀ i, i + 1 < M → u i ≠ u (i + 1)) ∧
  ∀ a b c d e, a < b → b < c → c < d → d < e → e < M →
    u a = u c → u c = u e → u b = u d → u a = u b

/-- `λ₃(r)`: the largest length of a Davenport–Schinzel sequence of order 3 over `r` letters. -/
noncomputable def lam (r : ℕ) : ℕ := sSup {M | ∃ u : ℕ → Fin r, IsDS u M}

lemma IsDS.mono {α : Type*} {u : ℕ → α} {M M' : ℕ} (h : IsDS u M) (hM : M' ≤ M) : IsDS u M' :=
  ⟨fun i hi => h.1 i (by omega), fun a b c d e h1 h2 h3 h4 h5 =>
    h.2 a b c d e h1 h2 h3 h4 (by omega)⟩

/-- Appending a letter that has not occurred. -/
lemma IsDS.append {α : Type*} {u : ℕ → α} {M : ℕ} (h : IsDS u M) {x : α} (hx : ∀ i < M, u i ≠ x) :
    IsDS (fun i => if i < M then u i else x) (M + 1) := by
  refine ⟨fun i hi => ?_, fun a b c d e h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  · simp only
    rw [ite_eq_left (by omega)]
    split_ifs with h1
    · exact h.1 i h1
    · exact hx i (by omega)
  · simp only at h6 h7 h8 ⊢
    rw [ite_eq_left (by omega), ite_eq_left (by omega)] at h6 h8
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by omega)] at h7
    split_ifs at h7 with h9
    · exact h.2 a b c d e h1 h2 h3 h4 h9 h6 h7 h8
    · exact absurd h7 (hx c (by omega))

lemma IsDS.congr {α : Type*} {u v : ℕ → α} {M : ℕ} (h : IsDS u M) (huv : ∀ i < M, v i = u i) :
    IsDS v M := by
  refine ⟨fun i hi => ?_, fun a b c d e h1 h2 h3 h4 h5 => ?_⟩
  · rw [huv i (by omega), huv (i + 1) hi]; exact h.1 i hi
  · rw [huv a (by omega), huv b (by omega), huv c (by omega), huv d (by omega), huv e h5]
    exact h.2 a b c d e h1 h2 h3 h4 h5

/-- A crude bound, enough for `λ₃(r)` to be a maximum. -/
lemma IsDS.length_le {r M : ℕ} {u : ℕ → Fin r} (h : IsDS u M) : M ≤ 2 * (r * r) + 1 := by
  classical
  have h1 : (Finset.range (M - 1)).card ≤
      2 * ((Finset.range (M - 1)).image fun i => (u i, u (i + 1))).card := by
    refine Finset.card_le_mul_card_image _ _ fun p _ => ?_
    by_contra hc
    rw [not_le, Finset.two_lt_card_iff] at hc
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := hc
    -- three places with the same ordered pair, sorted
    have main : ∀ x y z, x < y → y < z →
        x ∈ (Finset.range (M - 1)).filter (fun i => (u i, u (i + 1)) = p) →
        y ∈ (Finset.range (M - 1)).filter (fun i => (u i, u (i + 1)) = p) →
        z ∈ (Finset.range (M - 1)).filter (fun i => (u i, u (i + 1)) = p) → False := by
      intro x y z h1 h2 hx hy hz
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy hz
      have e1 := hx.2.trans hy.2.symm
      have e2 := hy.2.trans hz.2.symm
      simp only [Prod.mk.injEq] at e1 e2
      have n1 := h.1 x (by omega)
      have hxy' : x + 1 ≠ y := by
        intro h0; rw [← h0] at e1; exact n1 (e1.1)
      have hyz' : y + 1 ≠ z := by
        intro h0
        have := h.1 y (by omega)
        rw [h0] at this; exact this e2.1
      exact n1 (h.2 x (x + 1) y (y + 1) z (by omega) (by omega) (by omega) (by omega) (by omega)
        e1.1 e2.1 e1.2)
    rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hxz with b | b <;>
      rcases lt_or_gt_of_ne hyz with c | c
    · exact main _ _ _ a c hx hy hz
    · exact main _ _ _ b c hx hz hy
    · exact absurd (a.trans c) (not_lt.2 b.le)
    · exact main _ _ _ b a hz hx hy
    · exact main _ _ _ a b hy hx hz
    · exact absurd (b.trans c) (not_lt.2 a.le)
    · exact main _ _ _ c b hy hz hx
    · exact main _ _ _ c a hz hy hx
  have h2 : ((Finset.range (M - 1)).image fun i => (u i, u (i + 1))).card ≤ r * r := by
    refine (Finset.card_le_univ _).trans ?_
    simp
  rw [Finset.card_range] at h1
  omega

lemma bddAbove_ds (r : ℕ) : BddAbove {M | ∃ u : ℕ → Fin r, IsDS u M} :=
  ⟨2 * (r * r) + 1, fun _ ⟨_, h⟩ => h.length_le⟩

lemma IsDS.le_lam {r M : ℕ} {u : ℕ → Fin r} (h : IsDS u M) : M ≤ lam r :=
  le_csSup (bddAbove_ds r) ⟨u, h⟩

lemma exists_ds_lam {r : ℕ} (hr : 1 ≤ r) : ∃ u : ℕ → Fin r, IsDS u (lam r) :=
  Nat.sSup_mem (s := {M | ∃ u : ℕ → Fin r, IsDS u M})
    ⟨0, fun _ => ⟨0, hr⟩, by constructor <;> intros <;> omega⟩ (bddAbove_ds r)

/-- A longest sequence uses all letters. -/
lemma lam_uses_all {r : ℕ} {u : ℕ → Fin r} (h : IsDS u (lam r)) (x : Fin r) :
    ∃ i < lam r, u i = x := by
  by_contra hc
  push Not at hc
  have := (h.append hc).le_lam
  omega

/-- All smaller lengths occur with the same set of letters. -/
lemma exists_ds_of_length {α : Type*} [DecidableEq α] (M : ℕ) : ∀ (u : ℕ → α), IsDS u M →
    ∀ L, ((Finset.range M).image u).card ≤ L → L ≤ M →
      ∃ v : ℕ → α, IsDS v L ∧ (Finset.range L).image v = (Finset.range M).image u := by
  induction M with
  | zero =>
    intro u h L _ hL
    obtain rfl : L = 0 := by omega
    exact ⟨u, h, rfl⟩
  | succ M ih =>
    intro u h L hL1 hL2
    rcases Nat.lt_or_ge M L with h0 | h0
    · obtain rfl : L = M + 1 := by omega
      exact ⟨u, h, rfl⟩
    have himg : (Finset.range (M + 1)).image u = insert (u M) ((Finset.range M).image u) := by
      rw [Finset.range_add_one, Finset.image_insert]
    by_cases hx : u M ∈ (Finset.range M).image u
    · rw [himg, Finset.insert_eq_of_mem hx] at hL1 ⊢
      exact ih u (h.mono (Nat.le_succ M)) L hL1 h0
    · rw [himg, Finset.card_insert_of_notMem hx] at hL1
      obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      obtain ⟨v, hv, hvi⟩ := ih u (h.mono (Nat.le_succ M)) L (by omega) (by omega)
      have hnew : ∀ i < L, v i ≠ u M := by
        intro i hi he
        apply hx
        rw [← hvi, ← he]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
      refine ⟨_, hv.append hnew, ?_⟩
      rw [himg, ← hvi, Finset.range_add_one, Finset.image_insert, ite_eq_right (lt_irrefl _)]
      congr 1
      exact Finset.image_congr fun i hi => ite_eq_left (Finset.mem_range.1 hi)

/-! ### Renaming the letters -/

lemma exists_valid {r L : ℕ} (v : ℕ → Fin r) (hv : IsDS v L) (hs : ∀ x, ∃ i < L, v i = x) :
    ∃ u : Fin L → Fin r, Reduced u ∧ Valid u := by
  classical
  -- the place of the first appearance
  set fo : Fin r → ℕ := fun x => Nat.find (hs x) with hfo
  have fo1 : ∀ x, fo x < L ∧ v (fo x) = x := fun x => Nat.find_spec (hs x)
  have fo2 : ∀ i < L, fo (v i) ≤ i := fun i hi => Nat.find_min' (hs (v i)) ⟨hi, rfl⟩
  have foinj : Function.Injective fo := fun x y h => by rw [← (fo1 x).2, ← (fo1 y).2, h]
  -- `ρ` lists the letters by decreasing place of first appearance
  set ρ : Equiv.Perm (Fin r) := Fin.revPerm.trans (Tuple.sort fo) with hρ
  have hanti : ∀ i j, i < j → fo (ρ j) < fo (ρ i) := by
    intro i j hij
    have h1 : fo (ρ j) ≤ fo (ρ i) := by
      have := Tuple.monotone_sort fo (Fin.rev_le_rev.2 hij.le)
      simpa [hρ] using this
    exact lt_of_le_of_ne h1 fun h => absurd (ρ.injective (foinj h)) (ne_of_gt hij)
  refine ⟨fun i => ρ.symm (v i), fun i hi h => hv.1 i hi (ρ.symm.injective h), ?_, ?_, ?_⟩
  · intro x
    exact ⟨⟨fo (ρ x), (fo1 _).1⟩, by simp only; rw [(fo1 _).2, Equiv.symm_apply_apply]⟩
  · intro i hi
    refine ⟨⟨fo (ρ ⟨i + 1, hi⟩), (fo1 _).1⟩, ⟨fo (ρ ⟨i, by omega⟩), (fo1 _).1⟩,
      Fin.lt_def.2 (hanti _ _ (Fin.lt_def.2 (Nat.lt_succ_self _))), ?_, ?_⟩ <;>
    · simp only; rw [(fo1 _).2, Equiv.symm_apply_apply]
  · rintro ⟨x, y, z, t, hxy, hyz, hzt, hxz, hyt, hlt⟩
    simp only at hxz hyt hlt
    have h1 := hanti _ _ hlt
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    have h2 := fo2 x x.2
    have h3 := hv.2 (fo (v y)) x y z t (by omega) hxy hyz hzt t.2 (fo1 _).2
      (ρ.symm.injective hyt) (ρ.symm.injective hxz)
    rw [(fo1 _).2] at h3
    rw [h3] at hlt
    exact lt_irrefl _ hlt

/-! ### Theorem 1 -/

/-- The numbers `A r L` are positive for `r ≤ L ≤ λ₃(r)`. -/
theorem A_pos {r L : ℕ} (hr : 1 ≤ r) (h1 : r ≤ L) (h2 : L ≤ lam r) : 0 < A r L := by
  classical
  obtain ⟨u, hu⟩ := exists_ds_lam hr
  have himg : (Finset.range (lam r)).image u = Finset.univ := by
    ext x
    obtain ⟨i, hi, h⟩ := lam_uses_all hu x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    exact ⟨i, hi, h⟩
  obtain ⟨v, hv, hvi⟩ := exists_ds_of_length (lam r) u hu L (by rw [himg]; simpa using h1) h2
  rw [himg] at hvi
  obtain ⟨w, hw⟩ := exists_valid v hv fun x => by
    have : x ∈ (Finset.range L).image v := by rw [hvi]; exact Finset.mem_univ x
    simpa using this
  unfold A
  exact Finset.card_pos.2 ⟨w, by simpa using hw⟩

/-- They vanish for all other `L`. -/
theorem A_eq_zero {r L : ℕ} (h : L < r ∨ lam r < L) : A r L = 0 := by
  classical
  unfold A
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨hred, hs, -, hij⟩
  rcases h with h | h
  · have := Fintype.card_le_of_surjective u hs
    simp only [Fintype.card_fin] at this
    omega
  · have hL : 0 < L := by omega
    set v : ℕ → Fin r := fun i => if hi : i < L then u ⟨i, hi⟩ else u ⟨0, hL⟩ with hv
    have hv' : ∀ i (hi : i < L), v i = u ⟨i, hi⟩ := fun i hi => by simp [hv, hi]
    have : IsDS v L := by
      refine ⟨fun i hi => ?_, fun a b c d e h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
      · rw [hv' i (by omega), hv' _ hi]; exact hred i hi
      · rw [hv' a (by omega), hv' c (by omega)] at h6
        rw [hv' c (by omega), hv' e h5] at h7
        rw [hv' b (by omega), hv' d (by omega)] at h8
        rw [hv' a (by omega), hv' b (by omega)]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact hij ⟨_, _, _, _, Fin.lt_def.2 h1, Fin.lt_def.2 h2, Fin.lt_def.2 h3, h6, h8, hl⟩
        · exact hij ⟨_, _, _, _, Fin.lt_def.2 h2, Fin.lt_def.2 h3, Fin.lt_def.2 h4, h8, h7,
            by rw [← h6]; exact hl⟩
    have := this.le_lam
    omega

lemma le_lam {r : ℕ} (hr : 1 ≤ r) : r ≤ lam r := by
  have h : IsDS (fun i => if h : i < r then (⟨i, h⟩ : Fin r) else ⟨0, hr⟩) r := by
    refine ⟨fun i hi => ?_, fun a b c d e h1 h2 h3 h4 h5 h6 _ _ => ?_⟩
    · simp only
      rw [dif_pos (by omega), dif_pos hi]
      simp
    · simp only at h6
      rw [dif_pos (by omega), dif_pos (by omega)] at h6
      simp only [Fin.mk.injEq] at h6
      omega
  exact h.le_lam

/-- **Theorem 1.** For `n ≥ 1` the number of permutations of `n` letters that avoid 13-24 and have
`k` descents is the sum of `A (k+1) L * (n-1 choose L-1)` over `k + 1 ≤ L ≤ λ₃(k+1)`. By `A_pos`
all these `A (k+1) L` are positive. -/
theorem theorem_1 (n k : ℕ) (hn : 1 ≤ n) :
    a n k = ∑ L ∈ Finset.Icc (k + 1) (lam (k + 1)), A (k + 1) L * (n - 1).choose (L - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_sum, Nat.add_sub_cancel]
  have e1 : ∑ l ∈ Finset.range (m + 1), m.choose l * A (k + 1) (l + 1) =
      ∑ l ∈ Finset.range (max (m + 1) (lam (k + 1))), m.choose l * A (k + 1) (l + 1) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun l _ hl => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hl), zero_mul]
  have e2 : ∑ L ∈ Finset.Icc (k + 1) (lam (k + 1)), A (k + 1) L * m.choose (L - 1) =
      ∑ L ∈ Finset.Icc 1 (max (m + 1) (lam (k + 1))), A (k + 1) L * m.choose (L - 1) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (le_max_right _ _)) fun L hL hL' => ?_
    rw [Finset.mem_Icc] at hL hL'
    rw [A_eq_zero (by omega), zero_mul]
  rw [e1, e2]
  refine Finset.sum_nbij' (fun l => l + 1) (fun L => L - 1) ?_ ?_ ?_ ?_ ?_
  · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc]; omega
  · intro L hL; rw [Finset.mem_Icc] at hL; rw [Finset.mem_range]; omega
  · intro l _; simp
  · intro L hL; rw [Finset.mem_Icc] at hL; omega
  · intro l _; rw [Nat.add_sub_cancel, mul_comm]

end DS
