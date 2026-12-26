module

public import DS.Count

@[expose] public section

namespace DS

/-! ### Many avoiders: one permutation for every map `Fin (n - m) → Fin m` -/

section
variable {n m : ℕ} (g : Fin (n - m) → Fin m)

/-- The block of a value: `v` itself for `v < m`, the chosen one otherwise. -/
def blo (v : Fin n) : ℕ :=
  if h : (v : ℕ) < m then v else g ⟨v - m, by have := v.2; omega⟩

lemma blo_lt (v : Fin n) : blo g v < m := by
  unfold blo; split_ifs with h
  · exact h
  · exact (g _).2

lemma blo_small {v : Fin n} (h : (v : ℕ) < m) : blo g v = v := by
  unfold blo; rw [dif_pos h]

/-- Blocks in decreasing order; in a block the smallest element, then the others decreasing. -/
def key (v : Fin n) : ℕ := (m - blo g v) * (n + 1) + if (v : ℕ) < m then 0 else n - v

lemma key_part_le (v : Fin n) : (if (v : ℕ) < m then 0 else n - (v : ℕ)) ≤ n := by
  split_ifs <;> omega

lemma key_lt_of_blo {u v : Fin n} (h : blo g v < blo g u) : key g u < key g v := by
  unfold key
  have h1 := key_part_le (m := m) u
  have h2 := blo_lt g u
  have h3 : (m - blo g u + 1) * (n + 1) ≤ (m - blo g v) * (n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at h3
  omega

lemma key_injective : Function.Injective (key g : Fin n → ℕ) := by
  intro u v h
  have h1 : blo g u = blo g v := by
    rcases lt_trichotomy (blo g u) (blo g v) with h' | h' | h'
    · have := key_lt_of_blo g h'; omega
    · exact h'
    · have := key_lt_of_blo g h'; omega
  have hu := u.2
  have hv := v.2
  unfold key at h
  rw [h1] at h
  have h2 := Nat.add_left_cancel h
  by_cases a1 : (u : ℕ) < m <;> by_cases a2 : (v : ℕ) < m
  · rw [blo_small g a1, blo_small g a2] at h1; exact Fin.ext h1
  · rw [ite_eq_left a1, ite_eq_right a2] at h2; omega
  · rw [ite_eq_right a1, ite_eq_left a2] at h2; omega
  · rw [ite_eq_right a1, ite_eq_right a2] at h2; exact Fin.ext (by omega)

/-- The permutation. -/
def bperm : Equiv.Perm (Fin n) := Tuple.sort (key g)

lemma bperm_strict : StrictMono fun i => key g (bperm g i : Fin n) := by
  have h : Monotone (key g ∘ bperm g) := Tuple.monotone_sort (key g)
  exact h.strictMono_of_injective ((key_injective g).comp (bperm g).injective)

lemma key_small_iff {u v : Fin n} (hu : (u : ℕ) < m) (hv : ¬ (v : ℕ) < m) :
    key g u < key g v ↔ blo g v ≤ u := by
  constructor
  · intro h
    by_contra h'
    have := key_lt_of_blo g (u := v) (v := u) (by rw [blo_small g hu]; omega)
    omega
  · intro h
    rcases h.lt_or_eq with h' | h'
    · exact key_lt_of_blo g (by rwa [blo_small g hu])
    · unfold key
      rw [blo_small g hu, h', ite_eq_left hu, ite_eq_right hv]
      have := v.2
      omega

lemma bperm_avoids : ¬ Contains1324 (bperm g : Equiv.Perm (Fin n)) := by
  rintro ⟨i, j, hij, hj, h1, h2, h3⟩
  set x := bperm g (⟨i, by omega⟩ : Fin n) with hx
  set y := bperm g (⟨j, by omega⟩ : Fin n) with hy
  set z := bperm g (⟨j + 1, hj⟩ : Fin n) with hz
  have hyz : y < z := h2.trans h3
  have kxy : key g x < key g y := bperm_strict g (Fin.lt_def.2 (by simp only; omega))
  have kyz : key g y < key g z := bperm_strict g (Fin.lt_def.2 (by simp only; omega))
  have knone : ∀ u : Fin n, ¬ (key g y < key g u ∧ key g u < key g z) := by
    rintro u ⟨a1, a2⟩
    have e : u = bperm g ((bperm g).symm u) := ((bperm g).apply_symm_apply u).symm
    rw [e] at a1 a2
    have b1 := Fin.lt_def.1 ((bperm_strict g).lt_iff_lt.1 a1)
    have b2 := Fin.lt_def.1 ((bperm_strict g).lt_iff_lt.1 a2)
    simp only at b1 b2
    omega
  have hyz' := Fin.lt_def.1 hyz
  have hxy' := Fin.lt_def.1 h1
  by_cases hym : (y : ℕ) < m
  · have hxm : (x : ℕ) < m := by omega
    have := key_lt_of_blo g (u := y) (v := x) (by rw [blo_small g hym, blo_small g hxm]; exact hxy')
    omega
  · have hzm : ¬ (z : ℕ) < m := by omega
    rcases lt_trichotomy (blo g z) (blo g y) with h | h | h
    · have hb := blo_lt g z
      have hzn := z.2
      let u : Fin n := ⟨blo g z, by omega⟩
      have hum : (u : ℕ) < m := hb
      exact knone u ⟨key_lt_of_blo g (by rw [blo_small g hum]; exact h),
        (key_small_iff g hum hzm).2 le_rfl⟩
    · unfold key at kyz
      rw [h, ite_eq_right hym, ite_eq_right hzm] at kyz
      omega
    · have := key_lt_of_blo g h
      omega

lemma bperm_injective (hmn : m ≤ n) : Function.Injective
    (bperm : (Fin (n - m) → Fin m) → Equiv.Perm (Fin n)) := by
  intro g g' h
  have h1 : ∀ x y : Fin n, key g x < key g y ↔ key g' x < key g' y := by
    intro x y
    have e : ∀ (f : Fin (n - m) → Fin m) (x y : Fin n),
        key f x < key f y ↔ (bperm f).symm x < (bperm f).symm y := by
      intro f x y
      rw [← (bperm_strict f).lt_iff_lt]
      simp only [Equiv.apply_symm_apply]
    rw [e, e, h]
  funext w
  have hw := w.2
  let v : Fin n := ⟨w + m, by omega⟩
  have hv : ¬ (v : ℕ) < m := by simp [v]
  have ev : ∀ f : Fin (n - m) → Fin m, blo f v = f w := by
    intro f
    unfold blo
    rw [dif_neg hv]
    congr 2
    exact Fin.ext (by simp [v])
  have h2 : ∀ u : ℕ, u < m → (blo g v ≤ u ↔ blo g' v ≤ u) := by
    intro u hu
    let u' : Fin n := ⟨u, by omega⟩
    have := h1 u' v
    rwa [key_small_iff g (u := u') hu hv, key_small_iff g' (u := u') hu hv] at this
  have a1 := (h2 _ (blo_lt g v)).1 le_rfl
  have a2 := (h2 _ (blo_lt g' v)).2 le_rfl
  rw [ev, ev] at a1 a2
  exact Fin.ext (by omega)

end

theorem aTot_ge {n m : ℕ} (hmn : m ≤ n) : m ^ (n - m) ≤ aTot n := by
  classical
  unfold aTot
  have e : m ^ (n - m) = (Finset.univ : Finset (Fin (n - m) → Fin m)).card := by simp
  rw [e]
  refine Finset.card_le_card_of_injOn bperm (fun g _ => ?_) (bperm_injective hmn).injOn
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, bperm_avoids g⟩)

end DS
