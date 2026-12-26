module

public import DS.Longest

@[expose] public section

/-!
`λ₃(r) / r → ∞` (Hart and Sharir 1986). The construction below is a variant of the usual one.
A sequence is stored as a list of blocks. A block is live (`true`) or dead (`false`).
-/

namespace DS.Low

variable {α β : Type}

abbrev Seq (α : Type) := List (Bool × List α)

/-- The sequence itself. -/
def flat (S : Seq α) : List α := S.flatMap Prod.snd

@[simp] lemma flat_nil : flat ([] : Seq α) = [] := rfl
@[simp] lemma flat_cons (b : Bool × List α) (S : Seq α) : flat (b :: S) = b.2 ++ flat S := by
  simp [flat]
@[simp] lemma flat_append (S S' : Seq α) : flat (S ++ S') = flat S ++ flat S' := by
  simp [flat]

/-- The live letters. -/
def live : Seq α → List α
  | [] => []
  | (true, B) :: S => B ++ live S
  | (false, _) :: S => live S

/-- The number of live blocks. -/
def nl : Seq α → ℕ
  | [] => 0
  | (true, _) :: S => nl S + 1
  | (false, _) :: S => nl S

lemma live_append (S S' : Seq α) : live (S ++ S') = live S ++ live S' := by
  induction S with
  | nil => rfl
  | cons b S ih => obtain ⟨_ | _, B⟩ := b <;> simp [live, ih]

lemma nl_append (S S' : Seq α) : nl (S ++ S') = nl S + nl S' := by
  induction S with
  | nil => simp [nl]
  | cons b S ih => obtain ⟨_ | _, B⟩ := b <;> simp [nl, ih] <;> omega

lemma live_sub_flat {S : Seq α} {x : α} (h : x ∈ live S) : x ∈ flat S := by
  induction S with
  | nil => simp [live] at h
  | cons b S ih =>
    obtain ⟨_ | _, B⟩ := b
    · simp only [live] at h; simp [ih h]
    · simp only [live, List.mem_append] at h
      rcases h with h | h
      · simp [h]
      · simp [ih h]

/-- The invariant, read from the left. All live blocks have length `m`. Blocks have no repeated
letter. The letters of a block do not occur in a later live block. If `x` stands before `y` in a
live block, then no `y` is followed by an `x` after that block. -/
def Inv (m : ℕ) : Seq α → Prop
  | [] => True
  | (t, B) :: S => (t = true → B.length = m ∧ ∀ x y, [x, y].Sublist B → ¬ [y, x].Sublist (flat S)) ∧
      B.Nodup ∧ (∀ x ∈ B, x ∉ live S) ∧ Inv m S

/-- No `x y x y x` with `x ≠ y`. -/
def Free (l : List α) : Prop := ∀ x y, x ≠ y → ¬ [x, y, x, y, x].Sublist l

/-- Every letter occurs in a live block. -/
def Cov (S : Seq α) : Prop := ∀ x ∈ flat S, x ∈ live S

/-! ### The construction -/

/-- Append the letters `L` one by one at the ends of the live blocks of copy number `i` of `C`. -/
def ins (i : ℕ) : List α → Seq β → Seq (α ⊕ ℕ × β)
  | _, [] => []
  | L, (false, B) :: C => (false, B.map fun b => Sum.inr (i, b)) :: ins i L C
  | [], (true, B) :: C => (true, B.map fun b => Sum.inr (i, b)) :: ins i [] C
  | a :: L, (true, B) :: C => (true, (B.map fun b => Sum.inr (i, b)) ++ [Sum.inl a]) :: ins i L C

/-- Replace each live block `L` of `T` by a new copy of `C` with `L` spread over its live blocks,
followed by the dead block `L.reverse`. -/
def build (C : Seq β) : ℕ → Seq α → Seq (α ⊕ ℕ × β)
  | _, [] => []
  | i, (false, B) :: T => (false, B.map Sum.inl) :: build C i T
  | i, (true, L) :: T => ins i L C ++ (false, L.reverse.map Sum.inl) :: build C (i + 1) T

/-! #### Counting -/

lemma nl_ins (i : ℕ) (L : List α) (C : Seq β) : nl (ins i L C) = nl C := by
  induction C generalizing L with
  | nil => simp [ins, nl]
  | cons b C ih => obtain ⟨_ | _, B⟩ := b <;> cases L <;> simp [ins, nl, ih]

lemma length_ins (i : ℕ) (L : List α) (C : Seq β) : (ins i L C).length = C.length := by
  induction C generalizing L with
  | nil => simp [ins]
  | cons b C ih => obtain ⟨_ | _, B⟩ := b <;> cases L <;> simp [ins, ih]

lemma flat_length_ins (i : ℕ) (L : List α) (C : Seq β) (h : L.length = nl C) :
    (flat (ins i L C)).length = (flat C).length + L.length := by
  induction C generalizing L with
  | nil => simp [ins, nl] at h ⊢; simp [h]
  | cons b C ih =>
    obtain ⟨_ | _, B⟩ := b
    · simp only [nl] at h; cases L <;> simp [ins, ih _ h] <;> omega
    · cases L with
      | nil => simp [nl] at h
      | cons a L =>
        simp only [nl, List.length_cons, Nat.add_right_cancel_iff] at h
        simp [ins, ih _ h]; omega

lemma nl_build (C : Seq β) (i : ℕ) (T : Seq α) : nl (build C i T) = nl T * nl C := by
  induction T generalizing i with
  | nil => simp [build, nl]
  | cons b T ih =>
    obtain ⟨_ | _, B⟩ := b
    · simp [build, nl, ih]
    · simp [build, nl, nl_append, nl_ins, ih]; ring

lemma length_build (C : Seq β) (i : ℕ) (T : Seq α) :
    (build C i T).length = T.length + nl T * C.length := by
  induction T generalizing i with
  | nil => simp [build, nl]
  | cons b T ih =>
    obtain ⟨_ | _, B⟩ := b
    · simp [build, nl, ih]; ring
    · simp [build, nl, length_ins, ih]; ring

lemma flat_length_build (C : Seq β) (i : ℕ) (T : Seq α) (hT : Inv (nl C) T) :
    (flat (build C i T)).length = (flat T).length + nl T * ((flat C).length + nl C) := by
  induction T generalizing i with
  | nil => simp [build, nl]
  | cons b T ih =>
    obtain ⟨_ | _, B⟩ := b
    · obtain ⟨-, -, -, h⟩ := hT
      simp [build, nl, ih _ h]; ring
    · obtain ⟨h1, -, -, h⟩ := hT
      have hB := (h1 rfl).1
      simp [build, nl, ih _ h, flat_length_ins i B C hB, hB]; ring

/-! #### Letters -/

lemma mem_flat_ins {i : ℕ} {L : List α} {C : Seq β} {x : α ⊕ ℕ × β} (h : x ∈ flat (ins i L C)) :
    (∃ a ∈ L, x = Sum.inl a) ∨ ∃ b ∈ flat C, x = Sum.inr (i, b) := by
  induction C generalizing L with
  | nil => simp [ins] at h
  | cons b C ih =>
    obtain ⟨_ | _, B⟩ := b
    · have : ins i L ((false, B) :: C) = (false, B.map fun b => Sum.inr (i, b)) :: ins i L C := by
        cases L <;> rfl
      rw [this, flat_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨b, hb, rfl⟩ | h
      · exact Or.inr ⟨b, by simp [hb], rfl⟩
      · rcases ih h with h | ⟨b, hb, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, by simp [hb], rfl⟩
    · cases L with
      | nil =>
        rw [ins, flat_cons, List.mem_append, List.mem_map] at h
        rcases h with ⟨b, hb, rfl⟩ | h
        · exact Or.inr ⟨b, by simp [hb], rfl⟩
        · rcases ih h with h | ⟨b, hb, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, by simp [hb], rfl⟩
      | cons a L =>
        rw [ins, flat_cons, List.mem_append, List.mem_append, List.mem_map, List.mem_singleton] at h
        rcases h with (⟨b, hb, rfl⟩ | rfl) | h
        · exact Or.inr ⟨b, by simp [hb], rfl⟩
        · exact Or.inl ⟨a, by simp, rfl⟩
        · rcases ih h with ⟨a', ha', rfl⟩ | ⟨b, hb, rfl⟩
          · exact Or.inl ⟨a', by simp [ha'], rfl⟩
          · exact Or.inr ⟨b, by simp [hb], rfl⟩

lemma mem_live_ins {i : ℕ} {L : List α} {C : Seq β} {x : α ⊕ ℕ × β} (h : x ∈ live (ins i L C)) :
    (∃ a ∈ L, x = Sum.inl a) ∨ ∃ b ∈ live C, x = Sum.inr (i, b) := by
  induction C generalizing L with
  | nil => simp [ins, live] at h
  | cons b C ih =>
    obtain ⟨_ | _, B⟩ := b
    · have : ins i L ((false, B) :: C) = (false, B.map fun b => Sum.inr (i, b)) :: ins i L C := by
        cases L <;> rfl
      rw [this, live] at h
      simpa [live] using ih h
    · cases L with
      | nil =>
        rw [ins, live, List.mem_append, List.mem_map] at h
        rcases h with ⟨b, hb, rfl⟩ | h
        · exact Or.inr ⟨b, by simp [live, hb], rfl⟩
        · rcases ih h with h | ⟨b, hb, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, by simp [live, hb], rfl⟩
      | cons a L =>
        rw [ins, live, List.mem_append, List.mem_append, List.mem_map, List.mem_singleton] at h
        rcases h with (⟨b, hb, rfl⟩ | rfl) | h
        · exact Or.inr ⟨b, by simp [live, hb], rfl⟩
        · exact Or.inl ⟨a, by simp, rfl⟩
        · rcases ih h with ⟨a', ha', rfl⟩ | ⟨b, hb, rfl⟩
          · exact Or.inl ⟨a', by simp [ha'], rfl⟩
          · exact Or.inr ⟨b, by simp [live, hb], rfl⟩

lemma live_ins_inr {i : ℕ} {L : List α} {C : Seq β} {b : β} (h : b ∈ live C) :
    (Sum.inr (i, b) : α ⊕ ℕ × β) ∈ live (ins i L C) := by
  induction C generalizing L with
  | nil => simp [live] at h
  | cons c C ih =>
    obtain ⟨_ | _, B⟩ := c
    · have : ins i L ((false, B) :: C) = (false, B.map fun b => Sum.inr (i, b)) :: ins i L C := by
        cases L <;> rfl
      rw [this]; exact ih h
    · rw [live, List.mem_append] at h
      cases L with
      | nil =>
        rw [ins, live, List.mem_append]
        rcases h with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (ih h)
      | cons a L =>
        rw [ins, live, List.mem_append]
        rcases h with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (ih h)

lemma live_ins_inl {i : ℕ} {L : List α} {C : Seq β} (hL : L.length = nl C) {a : α} (h : a ∈ L) :
    (Sum.inl a : α ⊕ ℕ × β) ∈ live (ins i L C) := by
  induction C generalizing L with
  | nil => simp [nl] at hL; subst hL; simp at h
  | cons c C ih =>
    obtain ⟨_ | _, B⟩ := c
    · have : ins i L ((false, B) :: C) = (false, B.map fun b => Sum.inr (i, b)) :: ins i L C := by
        cases L <;> rfl
      rw [this]; exact ih hL h
    · cases L with
      | nil => simp at h
      | cons a' L =>
        simp only [nl, List.length_cons, Nat.add_right_cancel_iff] at hL
        rw [ins, live, List.mem_append]
        rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (by simp)
        · exact Or.inr (ih hL h)

lemma mem_live_build {C : Seq β} {i : ℕ} {T : Seq α} {x : α ⊕ ℕ × β} (h : x ∈ live (build C i T)) :
    (∃ a ∈ live T, x = Sum.inl a) ∨ ∃ j ≥ i, ∃ b ∈ live C, x = Sum.inr (j, b) := by
  induction T generalizing i with
  | nil => simp [build, live] at h
  | cons c T ih =>
    obtain ⟨_ | _, B⟩ := c
    · exact ih (by simpa [build, live] using h)
    · rw [build, live_append, List.mem_append, live] at h
      rcases h with h | h
      · rcases mem_live_ins h with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · exact Or.inl ⟨a, by simp [live, ha], rfl⟩
        · exact Or.inr ⟨i, le_rfl, b, hb, rfl⟩
      · rcases ih h with ⟨a, ha, rfl⟩ | ⟨j, hj, b, hb, rfl⟩
        · exact Or.inl ⟨a, by simp [live, ha], rfl⟩
        · exact Or.inr ⟨j, by omega, b, hb, rfl⟩

lemma mem_flat_build {C : Seq β} {i : ℕ} {T : Seq α} {x : α ⊕ ℕ × β} (h : x ∈ flat (build C i T)) :
    (∃ a ∈ flat T, x = Sum.inl a) ∨ ∃ j ≥ i, ∃ b ∈ flat C, x = Sum.inr (j, b) := by
  induction T generalizing i with
  | nil => simp [build] at h
  | cons c T ih =>
    obtain ⟨_ | _, B⟩ := c
    · rw [build, flat_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨a, ha, rfl⟩ | h
      · exact Or.inl ⟨a, by simp [ha], rfl⟩
      · rcases ih h with ⟨a, ha, rfl⟩ | h
        · exact Or.inl ⟨a, by simp [ha], rfl⟩
        · exact Or.inr h
    · rw [build, flat_append, List.mem_append, flat_cons, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨a, ha, rfl⟩ | h
      · rcases mem_flat_ins h with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · exact Or.inl ⟨a, by simp [ha], rfl⟩
        · exact Or.inr ⟨i, le_rfl, b, hb, rfl⟩
      · exact Or.inl ⟨a, by simpa using Or.inl ha, rfl⟩
      · rcases ih h with ⟨a, ha, rfl⟩ | ⟨j, hj, b, hb, rfl⟩
        · exact Or.inl ⟨a, by simp [ha], rfl⟩
        · exact Or.inr ⟨j, by omega, b, hb, rfl⟩

lemma cov_build {C : Seq β} (hC : Cov C) {m : ℕ} (hm : m = nl C) (i : ℕ) {T : Seq α}
    (hT : Inv m T) (hcov : ∀ x ∈ flat T, x ∈ live T) :
    ∀ x ∈ flat (build C i T), x ∈ live (build C i T) := by
  -- first the live letters of `T` stay live
  have key : ∀ (T : Seq α) (i : ℕ), Inv m T →
      (∀ a ∈ live T, (Sum.inl a : α ⊕ ℕ × β) ∈ live (build C i T)) ∧
      ∀ j b, (Sum.inr (j, b) : α ⊕ ℕ × β) ∈ flat (build C i T) → Sum.inr (j, b) ∈ live (build C i T) := by
    intro T
    induction T with
    | nil => intro i _; simp [live, build]
    | cons c T ih =>
      intro i hT
      obtain ⟨_ | _, B⟩ := c
      · obtain ⟨-, -, -, h⟩ := hT
        obtain ⟨h1, h2⟩ := ih i h
        refine ⟨fun a ha => h1 a ha, fun j b hb => ?_⟩
        rw [build, flat_cons, List.mem_append] at hb
        rcases hb with hb | hb
        · simp at hb
        · exact h2 j b hb
      · obtain ⟨h0, -, -, h⟩ := hT
        obtain ⟨h1, h2⟩ := ih (i + 1) h
        have hB : B.length = nl C := ((h0 rfl).1).trans hm
        refine ⟨fun a ha => ?_, fun j b hb => ?_⟩
        · rw [live, List.mem_append] at ha
          rw [build, live_append, List.mem_append, live]
          rcases ha with ha | ha
          · exact Or.inl (live_ins_inl hB ha)
          · exact Or.inr (h1 a ha)
        · rw [build, flat_append, List.mem_append, flat_cons, List.mem_append] at hb
          rw [build, live_append, List.mem_append, live]
          rcases hb with hb | hb | hb
          · rcases mem_flat_ins hb with ⟨a, _, h⟩ | ⟨b', hb', h⟩
            · simp at h
            · rw [h]; exact Or.inl (live_ins_inr (hC _ hb'))
          · simp at hb
          · exact Or.inr (h2 j b hb)
  obtain ⟨h1, h2⟩ := key T i hT
  intro x hx
  rcases x with a | ⟨j, b⟩
  · rcases mem_flat_build hx with ⟨a', ha', h⟩ | ⟨_, _, _, _, h⟩
    · obtain rfl := Sum.inl.inj h
      exact h1 _ (hcov _ ha')
    · simp at h
  · exact h2 j b hx

/-! #### Projections -/

/-- The letters of `T`. -/
def left : α ⊕ ℕ × β → Option α
  | Sum.inl a => some a
  | Sum.inr _ => none

/-- The letters of copy `i`. -/
def right (i : ℕ) : α ⊕ ℕ × β → Option β
  | Sum.inl _ => none
  | Sum.inr (j, b) => if j = i then some b else none

lemma right_map (i j : ℕ) (B : List β) :
    (B.map fun b => (Sum.inr (j, b) : α ⊕ ℕ × β)).filterMap (right i) = if j = i then B else [] := by
  induction B with
  | nil => simp
  | cons b B ih => 
    rw [List.map_cons, List.filterMap_cons, ih]
    by_cases h : j = i <;> simp [right, h]

lemma right_map_inl (i : ℕ) (B : List α) :
    (B.map fun a => (Sum.inl a : α ⊕ ℕ × β)).filterMap (right i) = [] := by
  induction B with
  | nil => simp
  | cons b B ih => rw [List.map_cons, List.filterMap_cons, ih]; simp [right]

lemma left_map (B : List α) :
    (B.map fun a => (Sum.inl a : α ⊕ ℕ × β)).filterMap left = B := by
  induction B with
  | nil => simp
  | cons b B ih => rw [List.map_cons, List.filterMap_cons, ih]; simp [left]

lemma left_map_inr (j : ℕ) (B : List β) :
    (B.map fun b => (Sum.inr (j, b) : α ⊕ ℕ × β)).filterMap left = [] := by
  induction B with
  | nil => simp
  | cons b B ih => rw [List.map_cons, List.filterMap_cons, ih]; simp [left]

lemma right_ins (i j : ℕ) (L : List α) (C : Seq β) :
    (flat (ins j L C)).filterMap (right i) = if j = i then flat C else [] := by
  induction C generalizing L with
  | nil => simp [ins]
  | cons c C ih =>
    obtain ⟨_ | _, B⟩ := c <;> cases L <;>
    · simp only [ins, flat_cons, List.filterMap_append, right_map, ih, List.filterMap_cons,
        List.filterMap_nil, right]
      split_ifs <;> simp

lemma left_ins (j : ℕ) (L : List α) (C : Seq β) (h : L.length = nl C) :
    (flat (ins j L C)).filterMap left = L := by
  induction C generalizing L with
  | nil => simp [nl] at h; subst h; simp [ins]
  | cons c C ih =>
    obtain ⟨_ | _, B⟩ := c
    · have : ins j L ((false, B) :: C) = (false, B.map fun b => Sum.inr (j, b)) :: ins j L C := by
        cases L <;> rfl
      rw [this, flat_cons, List.filterMap_append, left_map_inr, ih _ h]; rfl
    · cases L with
      | nil => simp [nl] at h
      | cons a L =>
        simp only [nl, List.length_cons, Nat.add_right_cancel_iff] at h
        rw [ins, flat_cons, List.filterMap_append, List.filterMap_append, left_map_inr, ih _ h]
        simp [left]

lemma right_build (C : Seq β) (i j : ℕ) (T : Seq α) :
    ((flat (build C j T)).filterMap (right i)).Sublist (flat C) ∧
      (i < j → (flat (build C j T)).filterMap (right i) = []) := by
  induction T generalizing j with
  | nil => simp [build]
  | cons c T ih =>
    obtain ⟨_ | _, B⟩ := c
    · rw [build, flat_cons, List.filterMap_append, right_map_inl, List.nil_append]
      exact ih j
    · rw [build, flat_append, flat_cons, List.filterMap_append, List.filterMap_append, right_map_inl,
        right_ins, List.nil_append]
      obtain ⟨h1, h2⟩ := ih (j + 1)
      by_cases h : j = i
      · subst h
        rw [ite_eq_left rfl, h2 (by omega), List.append_nil]
        exact ⟨List.Sublist.refl _, fun h => absurd h (lt_irrefl _)⟩
      · rw [ite_eq_right h, List.nil_append]
        exact ⟨h1, fun h' => h2 (by omega)⟩

/-- The sequence `T` with every live block `L` replaced by `L ++ L.reverse`. -/
def dbl : Seq α → List α
  | [] => []
  | (false, B) :: T => B ++ dbl T
  | (true, B) :: T => B ++ B.reverse ++ dbl T

lemma left_build (C : Seq β) (j : ℕ) (T : Seq α) (hT : Inv (nl C) T) :
    (flat (build C j T)).filterMap left = dbl T := by
  induction T generalizing j with
  | nil => simp [build, dbl]
  | cons c T ih =>
    obtain ⟨_ | _, B⟩ := c
    · obtain ⟨-, -, -, h⟩ := hT
      rw [build, flat_cons, List.filterMap_append, left_map, ih _ h]; rfl
    · obtain ⟨h0, -, -, h⟩ := hT
      rw [build, flat_append, flat_cons, List.filterMap_append, List.filterMap_append, left_map,
        left_ins _ _ _ (h0 rfl).1, ih _ h, dbl, List.append_assoc]

/-! #### Small facts about sublists -/

lemma order_nodup {l : List α} (h : l.Nodup) {p q : α} (h1 : [p, q].Sublist l) (h2 : [q, p].Sublist l) :
    False := by
  induction l with
  | nil => simp at h1
  | cons a l ih =>
    rw [List.nodup_cons] at h
    have mem : ∀ {p q : α}, [p, q].Sublist (a :: l) → [p, q].Sublist l ∨ (p = a ∧ q ∈ l) := by
      intro p q h
      rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
      · exact Or.inl h
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact Or.inr ⟨rfl, by simpa using h⟩
    rcases mem h1 with g1 | ⟨e1, g1⟩ <;> rcases mem h2 with g2 | ⟨e2, g2⟩
    · exact ih h.2 g1 g2
    · exact h.1 (e2 ▸ g1.subset (show q ∈ [p, q] by simp))
    · exact h.1 (e1 ▸ g2.subset (show p ∈ [q, p] by simp))
    · exact h.1 (e2 ▸ g1)

lemma pair_order {l : List α} {p q : α} (hpq : p ≠ q) (hp : p ∈ l) (hq : q ∈ l) :
    [p, q].Sublist l ∨ [q, p].Sublist l := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · exact absurd rfl hpq
    · exact Or.inl (List.Sublist.cons_cons _ (by simpa using hq'))
    · exact Or.inr (List.Sublist.cons_cons _ (by simpa using hp'))
    · rcases ih hp' hq' with h | h
      · exact Or.inl (h.cons _)
      · exact Or.inr (h.cons _)

lemma nodup_no_rep {l : List α} (h : l.Nodup) {x : α} (h2 : [x, x].Sublist l) : False := by
  have := h.sublist h2
  simp at this

/-! #### The invariant for the new sequence -/

lemma inv_ins {m : ℕ} (i : ℕ) (C : Seq β) (R : Seq (α ⊕ ℕ × β)) (hR1 : Inv (m + 1) R)
    (hR2 : ∀ b, (Sum.inr (i, b) : α ⊕ ℕ × β) ∉ flat R) :
    ∀ L : List α, L.length = nl C → L.Nodup → (∀ a ∈ L, (Sum.inl a : α ⊕ ℕ × β) ∉ live R) → Inv m C →
      Inv (m + 1) (ins i L C ++ R) := by
  have injr : Function.Injective fun b : β => (Sum.inr (i, b) : α ⊕ ℕ × β) := by
    intro b c h; simpa using h
  have hR0 : (flat R).filterMap (right i) = [] := by
    rw [List.filterMap_eq_nil_iff]
    rintro (a | ⟨j, b⟩) hx
    · rfl
    · by_cases h : j = i
      · subst h; exact absurd hx (hR2 b)
      · simp [right, h]
  induction C with
  | nil => intro L _ _ _ _; cases L <;> simpa [ins] using hR1
  | cons c C ih =>
    intro L hL hLn hR3 hC
    obtain ⟨_ | _, B⟩ := c
    · have : ins i L ((false, B) :: C) = (false, B.map fun b => Sum.inr (i, b)) :: ins i L C := by
        cases L <;> rfl
      rw [this, List.cons_append]
      obtain ⟨-, h2, h3, h4⟩ := hC
      refine ⟨by simp, h2.map injr, ?_, ih L hL hLn hR3 h4⟩
      intro x hx hx'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      rw [live_append, List.mem_append] at hx'
      rcases hx' with hx' | hx'
      · rcases mem_live_ins hx' with ⟨a, _, h⟩ | ⟨b', hb', h⟩
        · simp at h
        · obtain rfl := injr h
          exact h3 _ hb hb'
      · exact hR2 b (live_sub_flat hx')
    · cases L with
      | nil => simp [nl] at hL
      | cons a L =>
        simp only [nl, List.length_cons, Nat.add_right_cancel_iff] at hL
        rw [List.nodup_cons] at hLn
        obtain ⟨h1, h2, h3, h4⟩ := hC
        obtain ⟨h1a, h1b⟩ := h1 rfl
        rw [ins, List.cons_append]
        have haC : (Sum.inl a : α ⊕ ℕ × β) ∉ flat (ins i L C) := by
          intro h
          rcases mem_flat_ins h with ⟨a', ha', h⟩ | ⟨b', _, h⟩
          · obtain rfl := Sum.inl.inj h; exact hLn.1 ha'
          · simp at h
        refine ⟨fun _ => ⟨by simp [h1a], ?_⟩, ?_, ?_, ih L hL hLn.2
          (fun a' ha' => hR3 a' (by simp [ha'])) h4⟩
        · intro x y hxy hyx
          have hx : x ∈ B.map (fun b => (Sum.inr (i, b) : α ⊕ ℕ × β)) ++ [Sum.inl a] :=
            hxy.subset (by simp)
          have hy : y ∈ B.map (fun b => (Sum.inr (i, b) : α ⊕ ℕ × β)) ++ [Sum.inl a] :=
            hxy.subset (by simp)
          have hx' : ∃ b ∈ B, x = Sum.inr (i, b) := by
            rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
            rcases hx with ⟨b, hb, rfl⟩ | rfl
            · exact ⟨b, hb, rfl⟩
            · exfalso
              rcases List.sublist_append_iff.1 hxy with ⟨l1, l2, h, hl1, hl2⟩
              rcases l1 with _ | ⟨z, l1⟩
              · simp only [List.nil_append] at h
                have := hl2.length_le
                rw [← h] at this; simp at this
              · simp only [List.cons_append, List.cons.injEq] at h
                have := hl1.subset (List.mem_cons_self)
                rw [← h.1] at this
                simp at this
          obtain ⟨b, hb, rfl⟩ := hx'
          rw [flat_append] at hyx
          rw [List.mem_append, List.mem_map, List.mem_singleton] at hy
          rcases hy with ⟨c, hc, rfl⟩ | rfl
          · have g1 := hxy.filterMap (right i)
            have g2 := hyx.filterMap (right i)
            have e0 : [(Sum.inl a : α ⊕ ℕ × β)].filterMap (right i) = [] := rfl
            rw [List.filterMap_append, right_map, ite_eq_left rfl, e0, List.append_nil] at g1
            rw [List.filterMap_append, right_ins, ite_eq_left rfl, hR0, List.append_nil] at g2
            simp [right] at g1 g2
            exact h1b _ _ g1 g2
          · rcases List.sublist_append_iff.1 hyx with ⟨l1, l2, h, hl1, hl2⟩
            rcases l1 with _ | ⟨z, l1⟩
            · simp only [List.nil_append] at h
              rw [← h] at hl2
              exact hR2 b (hl2.subset (by simp))
            · simp only [List.cons_append, List.cons.injEq] at h
              have := hl1.subset (List.mem_cons_self)
              rw [← h.1] at this
              exact haC this
        · rw [List.nodup_append]
          refine ⟨h2.map injr, List.nodup_singleton _, ?_⟩
          intro x hx y hy hxy
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          rw [List.mem_singleton] at hy
          rw [hy] at hxy; simp at hxy
        · intro x hx hx'
          rw [live_append, List.mem_append] at hx'
          rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
          rcases hx with ⟨b, hb, rfl⟩ | rfl
          · rcases hx' with hx' | hx'
            · rcases mem_live_ins hx' with ⟨a, _, h⟩ | ⟨b', hb', h⟩
              · simp at h
              · obtain rfl := injr h
                exact h3 _ hb hb'
            · exact hR2 b (live_sub_flat hx')
          · rcases hx' with hx' | hx'
            · exact haC (live_sub_flat hx')
            · exact hR3 a (by simp) hx'

lemma inv_build {m : ℕ} {C : Seq β} (hC : Inv m C) (i : ℕ) {T : Seq α} (hT : Inv (nl C) T) :
    Inv (m + 1) (build C i T) := by
  have injl : Function.Injective (Sum.inl : α → α ⊕ ℕ × β) := Sum.inl_injective
  have hd : ∀ {T : Seq α} {i : ℕ} {a : α}, a ∉ live T →
      (Sum.inl a : α ⊕ ℕ × β) ∉ live (build C i T) := by
    intro T i a ha h
    rcases mem_live_build h with ⟨a', ha', h⟩ | ⟨_, _, _, _, h⟩
    · obtain rfl := Sum.inl.inj h; exact ha ha'
    · simp at h
  induction T generalizing i with
  | nil => trivial
  | cons c T ih =>
    obtain ⟨_ | _, B⟩ := c
    · obtain ⟨-, h2, h3, h4⟩ := hT
      refine ⟨by simp, h2.map injl, ?_, ih i h4⟩
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact hd (h3 a ha)
    · obtain ⟨h1, h2, h3, h4⟩ := hT
      rw [build]
      refine inv_ins i C ((false, B.reverse.map Sum.inl) :: build C (i + 1) T) ⟨by simp, (List.nodup_reverse.2 h2).map injl, ?_, ih (i + 1) h4⟩ ?_ B
        (h1 rfl).1 h2 ?_ hC
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact hd (h3 a (by simpa using ha))
      · intro b hb
        rw [flat_cons, List.mem_append] at hb
        rcases hb with hb | hb
        · simp at hb
        · rcases mem_flat_build hb with ⟨_, _, h⟩ | ⟨j, hj, _, _, h⟩
          · simp at h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; omega
      · intro a ha
        exact hd (h3 a ha)

/-! #### No `x y x y x` in the new sequence -/

/-- The doubled sequence contains no new alternation of letters that share no live block. -/
lemma sub_flat_of_sub_dbl {x y : α} (T : Seq α) (hT : ∀ B, (true, B) ∈ T → ¬ (x ∈ B ∧ y ∈ B)) :
    ∀ s : List α, s.IsChain (· ≠ ·) → (∀ z ∈ s, z = x ∨ z = y) → s.Sublist (dbl T) →
      s.Sublist (flat T) := by
  induction T with
  | nil => intro s _ _ h; simpa [dbl] using h
  | cons c T ih =>
    have ih' := ih fun B hB => hT B (List.mem_cons_of_mem _ hB)
    intro s hs hz h
    obtain ⟨_ | _, B⟩ := c
    · rw [dbl] at h
      obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.1 h
      rw [flat_cons]
      exact h1.append (ih' l2 (List.isChain_append.1 hs).2.1 (fun z hz' => hz z (by simp [hz'])) h2)
    · rw [dbl] at h
      obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.1 h
      rw [flat_cons]
      refine List.Sublist.append ?_
        (ih' l2 (List.isChain_append.1 hs).2.1 (fun z hz' => hz z (by simp [hz'])) h2)
      have hB := hT B (by simp)
      have hc := (List.isChain_append.1 hs).1
      have hmem : ∀ z ∈ l1, z ∈ B := fun z hz => by simpa using h1.subset hz
      rcases l1 with _ | ⟨z, _ | ⟨w, l⟩⟩
      · simp
      · simpa using hmem z (by simp)
      · exfalso
        have hzw : z ≠ w := by
          rw [List.isChain_cons_cons] at hc; exact hc.1
        have m1 := hmem z (by simp)
        have m2 := hmem w (by simp)
        rcases hz z (by simp) with rfl | rfl <;> rcases hz w (by simp) with rfl | rfl
        · exact hzw rfl
        · exact hB ⟨m1, m2⟩
        · exact hB ⟨m2, m1⟩
        · exact hzw rfl

lemma five_split {x y : α} {l1 l2 : List α} (h : [x, y, x, y, x] = l1 ++ l2) :
    (l1 = [] ∧ l2 = [x, y, x, y, x]) ∨ (l1 = [x] ∧ l2 = [y, x, y, x]) ∨
    (l1 = [x, y] ∧ l2 = [x, y, x]) ∨ (l1 = [x, y, x] ∧ l2 = [y, x]) ∨
    (l1 = [x, y, x, y] ∧ l2 = [x]) ∨ (l1 = [x, y, x, y, x] ∧ l2 = []) := by
  have h1 : l1 = [x, y, x, y, x].take l1.length := by rw [h]; simp
  have h2 : l2 = [x, y, x, y, x].drop l1.length := by rw [h]; simp
  have h3 : l1.length ≤ 5 := by
    have := congrArg List.length h
    simp at this; omega
  generalize l1.length = n at h1 h2 h3
  interval_cases n <;> simp at h1 h2 <;> simp [h1, h2]

lemma no_abab_palin {B : List α} (hB : B.Nodup) {x y : α} (hxy : x ≠ y) :
    ¬ [x, y, x, y].Sublist (B ++ B.reverse) := by
  intro h
  have hB' := List.nodup_reverse.2 hB
  obtain ⟨l1, l2, h0, h1, h2⟩ := List.sublist_append_iff.1 h
  rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, l1⟩⟩⟩
  · simp only [List.nil_append] at h0; subst h0
    have : [y, y].Sublist [x, y, x, y] := List.Sublist.cons _ (List.Sublist.cons_cons _ (by simp))
    exact nodup_no_rep hB' (this.trans h2)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
    obtain ⟨-, rfl⟩ := h0
    have : [y, y].Sublist [y, x, y] := List.Sublist.cons_cons _ (by simp)
    exact nodup_no_rep hB' (this.trans h2)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
    obtain ⟨rfl, rfl, rfl⟩ := h0
    have := List.reverse_sublist.2 h2
    rw [List.reverse_reverse] at this
    exact order_nodup hB h1 (by simpa using this)
  · simp only [List.cons_append, List.cons.injEq] at h0
    obtain ⟨rfl, rfl, rfl, -⟩ := h0
    have : [x, x].Sublist (x :: y :: x :: l1) := List.Sublist.cons_cons _ (by simp)
    exact nodup_no_rep hB (this.trans h1)

lemma no_qpq_palin {B : List α} (hB : B.Nodup) {p q : α} (hpq : [p, q].Sublist B) :
    ¬ [q, p, q].Sublist (B ++ B.reverse) := by
  intro h
  have hB' := List.nodup_reverse.2 hB
  have hr : [q, p].Sublist B.reverse := by
    have := List.reverse_sublist.2 hpq; simpa using this
  obtain ⟨l1, l2, h0, h1, h2⟩ := List.sublist_append_iff.1 h
  rcases l1 with _ | ⟨a, _ | ⟨b, l1⟩⟩
  · simp only [List.nil_append] at h0; subst h0
    exact nodup_no_rep hB' ((List.Sublist.cons_cons _ (by simp) : [q, q].Sublist [q, p, q]).trans h2)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
    obtain ⟨-, rfl⟩ := h0
    exact order_nodup hB' hr h2
  · simp only [List.cons_append, List.cons.injEq] at h0
    obtain ⟨rfl, rfl, -⟩ := h0
    exact order_nodup hB hpq ((List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (by simp))).trans h1)

lemma no_five_of_shared {m : ℕ} {x y : α} (hxy : x ≠ y) (T : Seq α) (hT : Inv m T)
    (hs : ∃ B, (true, B) ∈ T ∧ x ∈ B ∧ y ∈ B) : ¬ [x, y, x, y, x].Sublist (dbl T) := by
  have live_of : ∀ {T : Seq α} {B : List α} {z : α}, (true, B) ∈ T → z ∈ B → z ∈ live T := by
    intro T B z h hz
    induction T with
    | nil => simp at h
    | cons c T ih =>
      obtain ⟨t, A⟩ := c
      rcases List.mem_cons.1 h with h' | h'
      · simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        simp [live, hz]
      · have := ih h'
        cases t <;> simp [live, this]
  induction T with
  | nil => simp at hs
  | cons c T ih =>
    obtain ⟨t, A⟩ := c
    obtain ⟨h1, h2, h3, h4⟩ := hT
    intro h
    by_cases hA : t = true ∧ x ∈ A ∧ y ∈ A
    · obtain ⟨rfl, hx, hy⟩ := hA
      rw [dbl] at h
      obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
      have hchain : l2.IsChain (· ≠ ·) := by
        have : [x, y, x, y, x].IsChain (· ≠ ·) := by simp [hxy, hxy.symm]
        rw [h0] at this
        exact (List.isChain_append.1 this).2.1
      have hz : ∀ z ∈ l2, z = x ∨ z = y := by
        intro z hz
        have : z ∈ [x, y, x, y, x] := by rw [h0]; simp [hz]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        tauto
      have g3 := sub_flat_of_sub_dbl (x := x) (y := y) T
        (fun B hB hc => h3 x hx (live_of hB hc.1)) l2 hchain hz g2
      have hord := (h1 rfl).2
      have pq : ∀ p q, [p, q].Sublist A → ¬ [q, p].Sublist l2 := fun p q hp hq =>
        hord p q hp (hq.trans g3)
      have hxy2 := pair_order hxy hx hy
      have both : ¬ ([x, y].Sublist l2 ∧ [y, x].Sublist l2) := by
        rintro ⟨c1, c2⟩
        rcases hxy2 with h | h
        · exact pq _ _ h c2
        · exact pq _ _ h c1
      have s1 : [x, y].Sublist [x, y, x] := by simp [List.sublist_cons_iff]
      have s2 : [y, x].Sublist [x, y, x] := by simp [List.sublist_cons_iff]
      have s3 : [x, y, x].Sublist [y, x, y, x] := by simp [List.sublist_cons_iff]
      have s4 : [y, x, y, x].Sublist [x, y, x, y, x] := by simp [List.sublist_cons_iff]
      rcases five_split h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact both ⟨(s1.trans s3).trans s4, (s2.trans s3).trans s4⟩
      · exact both ⟨s1.trans s3, s2.trans s3⟩
      · exact both ⟨s1, s2⟩
      · rcases hxy2 with h | h
        · exact pq _ _ h (List.Sublist.refl _)
        · exact no_qpq_palin h2 h g1
      · exact no_abab_palin h2 hxy g1
      · exact no_abab_palin h2 hxy (List.Sublist.trans (by simp [List.sublist_cons_iff]) g1)
    · obtain ⟨B, hB, hx, hy⟩ := hs
      have hB' : (true, B) ∈ T := by
        rcases List.mem_cons.1 hB with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact absurd ⟨rfl, hx, hy⟩ hA
        · exact h
      have hxA : x ∉ A := fun hc => h3 x hc (live_of hB' hx)
      apply ih h4 ⟨B, hB', hx, hy⟩
      have drop : ∀ (P Q : List α), (∀ z ∈ P, z ∈ A) → [x, y, x, y, x].Sublist (P ++ Q) →
          [x, y, x, y, x].Sublist Q := by
        intro P Q hP h
        obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
        rcases l1 with _ | ⟨a, l1⟩
        · rw [h0]; exact g2
        · simp only [List.cons_append, List.cons.injEq] at h0
          exact absurd (hP _ (g1.subset List.mem_cons_self)) (h0.1 ▸ hxA)
      cases t
      · exact drop A _ (fun _ h => h) h
      · exact drop (A ++ A.reverse) _ (fun z h => by simpa using h) h

lemma free_dbl {m : ℕ} {T : Seq α} (hT : Inv m T) (hF : Free (flat T)) : Free (dbl T) := by
  intro x y hxy h
  by_cases hs : ∃ B, (true, B) ∈ T ∧ x ∈ B ∧ y ∈ B
  · exact no_five_of_shared hxy T hT hs h
  · push Not at hs
    refine hF x y hxy (sub_flat_of_sub_dbl (x := x) (y := y) T (fun B hB hc => hs B hB hc.1 hc.2) _
      (by simp [hxy, hxy.symm]) (fun z hz => ?_) h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    tauto

/-- The copies come one after the other. -/
lemma copies_sorted {C : Seq β} {T : Seq α} {k i j : ℕ} {b c : β}
    (h : [(Sum.inr (i, b) : α ⊕ ℕ × β), Sum.inr (j, c)].Sublist (flat (build C k T))) : i ≤ j := by
  induction T generalizing k with
  | nil => simp [build] at h
  | cons d T ih =>
    obtain ⟨_ | _, B⟩ := d
    · rw [build, flat_cons] at h
      obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
      rcases l1 with _ | ⟨a, l1⟩
      · simp only [List.nil_append] at h0; rw [← h0] at g2; exact ih g2
      · simp only [List.cons_append, List.cons.injEq] at h0
        have := g1.subset List.mem_cons_self
        rw [← h0.1] at this; simp at this
    · rw [build, flat_append] at h
      obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
      have key : ∀ {j c}, (Sum.inr (j, c) : α ⊕ ℕ × β) ∈
          flat ((false, B.reverse.map Sum.inl) :: build C (k + 1) T) → k + 1 ≤ j := by
        intro j c h
        rw [flat_cons, List.mem_append] at h
        rcases h with h | h
        · simp at h
        · rcases mem_flat_build h with ⟨_, _, h⟩ | ⟨j', hj', _, _, h⟩
          · simp at h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; omega
      have key' : ∀ {j c}, (Sum.inr (j, c) : α ⊕ ℕ × β) ∈ flat (ins k B C) → j = k := by
        intro j c h
        rcases mem_flat_ins h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · simp at h
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact h.1
      rcases l1 with _ | ⟨a, _ | ⟨a', l1⟩⟩
      · simp only [List.nil_append] at h0
        rw [← h0, flat_cons] at g2
        obtain ⟨l1', l2', h0', g1', g2'⟩ := List.sublist_append_iff.1 g2
        rcases l1' with _ | ⟨a, l1'⟩
        · simp only [List.nil_append] at h0'; rw [← h0'] at g2'; exact ih g2'
        · simp only [List.cons_append, List.cons.injEq] at h0'
          have := g1'.subset List.mem_cons_self
          rw [← h0'.1] at this; simp at this
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have a1 := key' (g1.subset List.mem_cons_self)
        have a2 := key (g2.subset List.mem_cons_self)
        omega
      · simp only [List.cons_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl, -⟩ := h0
        have a1 := key' (g1.subset List.mem_cons_self)
        have a2 := key' (g1.subset (List.mem_cons_of_mem _ List.mem_cons_self))
        omega

lemma not_mem_rest {C : Seq β} {T : Seq α} {B : List α} {k : ℕ} {b : β} :
    (Sum.inr (k, b) : α ⊕ ℕ × β) ∉ flat ((false, B.reverse.map Sum.inl) :: build C (k + 1) T) := by
  intro h
  rw [flat_cons, List.mem_append] at h
  rcases h with h | h
  · simp at h
  · rcases mem_flat_build h with ⟨_, _, h⟩ | ⟨j', hj', _, _, h⟩
    · simp at h
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; omega

lemma skip_inl {B : List α} {R : List (α ⊕ ℕ × β)} {x : ℕ × β} {s : List (α ⊕ ℕ × β)}
    (h : (Sum.inr x :: s).Sublist (B.map Sum.inl ++ R)) : (Sum.inr x :: s).Sublist R := by
  obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
  rcases l1 with _ | ⟨a, l1⟩
  · simp only [List.nil_append] at h0; rw [h0]; exact g2
  · simp only [List.cons_append, List.cons.injEq] at h0
    have := g1.subset List.mem_cons_self
    rw [← h0.1] at this; simp at this

lemma live_of_bab {C : Seq β} {T : Seq α} {k i : ℕ} {a : α} {b : β}
    (h : [(Sum.inr (i, b) : α ⊕ ℕ × β), Sum.inl a, Sum.inr (i, b)].Sublist (flat (build C k T))) :
    a ∈ live T := by
  induction T generalizing k with
  | nil => simp [build] at h
  | cons d T ih =>
    obtain ⟨_ | _, B⟩ := d
    · rw [build, flat_cons] at h
      exact ih (skip_inl h)
    · rw [build, flat_append] at h
      obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
      rw [live, List.mem_append]
      rcases l1 with _ | ⟨x, _ | ⟨y, l1⟩⟩
      · simp only [List.nil_append] at h0
        rw [← h0, flat_cons] at g2
        exact Or.inr (ih (skip_inl g2))
      · exfalso
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have a1 := g1.subset List.mem_cons_self
        rcases mem_flat_ins a1 with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · simp at h
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact not_mem_rest (b := b) (g2.subset (by simp))
      · simp only [List.cons_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl, -⟩ := h0
        have a1 := g1.subset (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases mem_flat_ins a1 with ⟨a', ha', h⟩ | ⟨_, _, h⟩
        · obtain rfl := Sum.inl.inj h; exact Or.inl ha'
        · simp at h

lemma no_abab {C : Seq β} {T : Seq α} (hT : Inv (nl C) T) {k i : ℕ} {a : α} {b : β} :
    ¬ [(Sum.inl a : α ⊕ ℕ × β), Sum.inr (i, b), Sum.inl a, Sum.inr (i, b)].Sublist
      (flat (build C k T)) := by
  induction T generalizing k with
  | nil => simp [build]
  | cons d T ih =>
    -- the same step for a dead block in front
    have step : ∀ (B : List α) (k : ℕ), (∀ a ∈ B, a ∉ live T) → Inv (nl C) T →
        ¬ [(Sum.inl a : α ⊕ ℕ × β), Sum.inr (i, b), Sum.inl a, Sum.inr (i, b)].Sublist
          (B.map Sum.inl ++ flat (build C k T)) := by
      intro B k hB hT h
      obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
      rcases l1 with _ | ⟨x, _ | ⟨y, l1⟩⟩
      · simp only [List.nil_append] at h0
        rw [← h0] at g2; exact ih hT g2
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have a1 := g1.subset List.mem_cons_self
        exact hB a (by simpa using a1) (live_of_bab g2)
      · simp only [List.cons_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl, -⟩ := h0
        have a1 := g1.subset (List.mem_cons_of_mem _ List.mem_cons_self)
        simp at a1
    obtain ⟨_ | _, B⟩ := d
    · obtain ⟨-, -, h3, h4⟩ := hT
      rw [build, flat_cons]
      exact step B k h3 h4
    · obtain ⟨h1, h2, h3, h4⟩ := hT
      rw [build, flat_append]
      intro h
      obtain ⟨l1, l2, h0, g1, g2⟩ := List.sublist_append_iff.1 h
      have hrest : ∀ a ∈ B.reverse, a ∉ live T := fun a ha => h3 a (by simpa using ha)
      rcases l1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, l1⟩⟩⟩
      · simp only [List.nil_append] at h0
        rw [← h0, flat_cons] at g2
        exact step B.reverse (k + 1) hrest h4 g2
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have a1 := g1.subset List.mem_cons_self
        rcases mem_flat_ins a1 with ⟨a', ha', h⟩ | ⟨_, _, h⟩
        · obtain rfl := Sum.inl.inj h
          rw [flat_cons] at g2
          exact h3 _ ha' (live_of_bab (skip_inl g2))
        · simp at h
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl, rfl⟩ := h0
        have a1 := g1.subset (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases mem_flat_ins a1 with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · simp at h
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact not_mem_rest (b := b) (g2.subset (by simp))
      · simp only [List.cons_append, List.cons.injEq] at h0
        obtain ⟨rfl, rfl, rfl, -⟩ := h0
        have g3 := g1.filterMap left
        rw [left_ins _ _ _ (h1 rfl).1] at g3
        have g4 : [a, a].Sublist (List.filterMap left
            ((Sum.inl a : α ⊕ ℕ × β) :: Sum.inr (i, b) :: Sum.inl a :: l1)) := by
          simp [left]
        exact nodup_no_rep h2 (g4.trans g3)

lemma free_build {C : Seq β} (hC : Free (flat C)) {T : Seq α} (hT : Inv (nl C) T)
    (hF : Free (flat T)) (k : ℕ) : Free (flat (build C k T)) := by
  intro x y hxy h
  rcases x with a | ⟨i, b⟩ <;> rcases y with a' | ⟨j, c⟩
  · have g := h.filterMap left
    rw [left_build _ _ _ hT] at g
    exact free_dbl hT hF a a' (fun h => hxy (by rw [h])) (by simpa [left] using g)
  · exact no_abab hT ((by simp [List.sublist_cons_iff] :
      [(Sum.inl a : α ⊕ ℕ × β), Sum.inr (j, c), Sum.inl a, Sum.inr (j, c)].Sublist _).trans h)
  · exact no_abab hT ((by simp [List.sublist_cons_iff] :
      [(Sum.inl a' : α ⊕ ℕ × β), Sum.inr (i, b), Sum.inl a', Sum.inr (i, b)].Sublist _).trans h)
  · have h1 : i ≤ j := copies_sorted (List.Sublist.trans (by simp [List.sublist_cons_iff]) h :
      [(Sum.inr (i, b) : α ⊕ ℕ × β), Sum.inr (j, c)].Sublist _)
    have h2 : j ≤ i := copies_sorted (List.Sublist.trans (by simp [List.sublist_cons_iff]) h :
      [(Sum.inr (j, c) : α ⊕ ℕ × β), Sum.inr (i, b)].Sublist _)
    obtain rfl : i = j := le_antisymm h1 h2
    have g := (h.filterMap (right i)).trans (right_build C i k T).1
    exact hC b c (fun h => hxy (by rw [h])) (by simpa [right] using g)

/-! ### Existence -/

theorem exists_good (p : ℕ) (hp : 1 ≤ p) (k : ℕ) : ∀ m, ∃ (α : Type) (S : Seq α),
    Inv m S ∧ Free (flat S) ∧ Cov S ∧ 1 ≤ nl S ∧ (1 ≤ k → p ≤ nl S) ∧
      (flat S).length = (k + 1) * m * nl S ∧ p * S.length ≤ nl S * (p + k * m) := by
  induction k with
  | zero =>
    intro m
    refine ⟨ℕ, [(true, List.range m)], ⟨fun _ => ⟨by simp, by simp⟩, List.nodup_range, by simp [live],
      trivial⟩, ?_, ?_, by simp [nl], by simp, by simp [nl], by simp [nl]⟩
    · intro x y _ h
      simp only [flat_cons, flat_nil, List.append_nil] at h
      exact nodup_no_rep List.nodup_range
        ((by simp [List.sublist_cons_iff] : [x, x].Sublist [x, y, x, y, x]).trans h)
    · intro x hx; simpa [live] using hx
  | succ k ihk =>
    intro m
    induction m with
    | zero =>
      have e1 : ∀ p, nl (List.replicate p (true, ([] : List ℕ))) = p := by
        intro p; induction p with
        | zero => rfl
        | succ p ih => rw [List.replicate_succ, nl, ih]
      have e2 : ∀ p, flat (List.replicate p (true, ([] : List ℕ))) = [] := by
        intro p; induction p with
        | zero => rfl
        | succ p ih => rw [List.replicate_succ, flat_cons, ih]; rfl
      have e3 : ∀ p, Inv 0 (List.replicate p (true, ([] : List ℕ))) := by
        intro p; induction p with
        | zero => trivial
        | succ p ih => exact ⟨fun _ => ⟨rfl, by simp⟩, List.nodup_nil, by simp, ih⟩
      refine ⟨ℕ, List.replicate p (true, []), e3 p, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y _ h; rw [e2] at h; simp at h
      · intro x hx; rw [e2] at hx; simp at hx
      · rw [e1]; exact hp
      · intro _; rw [e1]
      · rw [e2]; simp
      · rw [e1]; simp
    | succ m ihm =>
      obtain ⟨β, C, c1, c2, c3, c4, c5, c6, c7⟩ := ihm
      obtain ⟨α, T, t1, t2, t3, t4, t5, t6, t7⟩ := ihk (nl C)
      have hM : p ≤ nl C := c5 (by omega)
      refine ⟨α ⊕ ℕ × β, build C 0 T, inv_build c1 0 t1, free_build c2 t1 t2 0,
        cov_build c3 rfl 0 t1 t3, ?_, ?_, ?_, ?_⟩
      · rw [nl_build]; exact Nat.mul_pos t4 c4
      · intro _; rw [nl_build]
        calc p ≤ nl C := hM
          _ ≤ nl T * nl C := Nat.le_mul_of_pos_left _ t4
      · rw [flat_length_build C 0 T t1, nl_build, t6, c6]; ring
      · rw [length_build, nl_build, mul_add]
        have e1 : p * (nl T * C.length) ≤ nl T * (nl C * (p + (k + 1) * m)) := by
          calc p * (nl T * C.length) = nl T * (p * C.length) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ c7
        have e2 : nl T * (p + k * nl C) ≤ nl T * ((k + 1) * nl C) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [add_mul, one_mul]; omega
        calc p * T.length + p * (nl T * C.length)
            ≤ nl T * ((k + 1) * nl C) + nl T * (nl C * (p + (k + 1) * m)) :=
              add_le_add (t7.trans e2) e1
          _ = nl T * nl C * (p + (k + 1) * (m + 1)) := by ring

/-! ### From blocks to Davenport–Schinzel sequences -/

lemma exists_chain (S : Seq α) (hS : ∀ b ∈ S, b.2.Nodup) :
    ∃ s : List α, s.Sublist (flat S) ∧ s.IsChain (· ≠ ·) ∧ (flat S).length ≤ s.length + S.length := by
  classical
  induction S with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons c S ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih fun b hb => hS b (List.mem_cons_of_mem _ hb)
    have hB : c.2.Nodup := hS c (by simp)
    have hBc : c.2.IsChain (· ≠ ·) := List.Pairwise.isChain hB
    by_cases hc : ∀ x ∈ c.2.getLast?, ∀ y ∈ s.head?, x ≠ y
    · refine ⟨c.2 ++ s, by rw [flat_cons]; exact (List.Sublist.refl _).append h1,
        List.isChain_append.2 ⟨hBc, h2, hc⟩, ?_⟩
      rw [flat_cons]; simp only [List.length_append, List.length_cons]; omega
    · push Not at hc
      obtain ⟨x, hx, y, hy, hxy⟩ := hc
      subst hxy
      have h4 : s = x :: s.tail := by
        cases s with
        | nil => simp at hy
        | cons z s => simp at hy; simp [hy]
      have h5 : s.tail.IsChain (· ≠ ·) := by rw [h4] at h2; exact h2.tail
      refine ⟨c.2 ++ s.tail, by
        rw [flat_cons]; exact (List.Sublist.refl _).append ((List.tail_sublist s).trans h1),
        List.isChain_append.2 ⟨hBc, h5, ?_⟩, ?_⟩
      · intro x' hx' y' hy'
        obtain rfl : x = x' := by
          rw [Option.mem_def] at hx hx'; rw [hx] at hx'; exact Option.some.inj hx'
        rw [h4] at h2
        cases ht : s.tail with
        | nil => rw [ht] at hy'; simp at hy'
        | cons z t =>
          rw [ht] at h2 hy'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
          rw [← hy']
          exact (List.isChain_cons_cons.1 h2).1
      · rw [flat_cons]
        have : s.length = s.tail.length + 1 := by rw [h4]; simp
        simp only [List.length_append, List.length_cons]; omega

lemma length_le_lam {s : List α} (hs : s.IsChain (· ≠ ·)) (hF : Free s) {r : ℕ} (hr : 1 ≤ r)
    (g : α → Fin r) (hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) : s.length ≤ lam r := by
  set u : ℕ → Fin r := fun i => if h : i < s.length then g s[i] else ⟨0, hr⟩ with hu
  have hu' : ∀ i (h : i < s.length), u i = g s[i] := fun i h => by simp [hu, h]
  have hinj : ∀ i j (hi : i < s.length) (hj : j < s.length), u i = u j → s[i] = s[j] := by
    intro i j hi hj h
    rw [hu' i hi, hu' j hj] at h
    exact hg _ (List.getElem_mem hi) _ (List.getElem_mem hj) h
  have : IsDS u s.length := by
    refine ⟨fun i hi h => ?_, fun a b c d e h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    · exact (List.isChain_iff_getElem.1 hs i hi) (hinj _ _ _ _ h)
    · by_contra hne
      have e1 := hinj a c (by omega) (by omega) h6
      have e2 := hinj c e (by omega) h5 h7
      have e3 := hinj b d (by omega) (by omega) h8
      have hne' : s[a]'(by omega) ≠ s[b]'(by omega) := by
        intro h; apply hne; rw [hu' a (by omega), hu' b (by omega), h]
      have hsub := List.map_getElem_sublist (l := s) (is := [⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩,
        ⟨d, by omega⟩, ⟨e, h5⟩]) (by
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Fin.mk_lt_mk]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> first | omega | simp)
      simp only [List.map_cons, List.map_nil, List.get_eq_getElem] at hsub
      replace hsub : [s[a]'(by omega), s[b]'(by omega), s[c]'(by omega), s[d]'(by omega),
        s[e]].Sublist s := hsub
      rw [← e2, ← e1, ← e3] at hsub
      exact hF _ _ hne' hsub
  exact this.le_lam

lemma length_live {m : ℕ} {S : Seq α} (h : Inv m S) : (live S).length = m * nl S := by
  induction S with
  | nil => simp [live, nl]
  | cons c S ih =>
    obtain ⟨_ | _, B⟩ := c
    · exact ih h.2.2.2
    · rw [live, List.length_append, ih h.2.2.2, (h.1 rfl).1, nl]; ring

lemma nodup_of_inv {m : ℕ} {S : Seq α} (h : Inv m S) : ∀ b ∈ S, b.2.Nodup := by
  induction S with
  | nil => simp
  | cons c S ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.2.1
    · exact ih h.2.2.2 b hb

/-- For every `k` there is `r` with `λ₃(r) + r ≥ k r`. -/
theorem exists_ratio (k : ℕ) (hk : 1 ≤ k) : ∃ r, 1 ≤ r ∧ k * r ≤ lam r + r := by
  classical
  obtain ⟨α, S, h1, h2, h3, h4, -, h6, h7⟩ := exists_good k hk k 1
  refine ⟨nl S, h4, ?_⟩
  obtain ⟨s, s1, s2, s3⟩ := exists_chain S (nodup_of_inv h1)
  set A := (live S).toFinset with hA
  have hAc : A.card ≤ nl S := by
    refine (List.toFinset_card_le _).trans ?_
    rw [length_live h1, one_mul]
  have hsA : ∀ x ∈ s, x ∈ A := fun x hx => by
    rw [hA, List.mem_toFinset]; exact h3 x (s1.subset hx)
  let g : α → Fin (nl S) := fun x =>
    if h : x ∈ A then Fin.castLE hAc (A.equivFin ⟨x, h⟩) else ⟨0, h4⟩
  have hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y := by
    intro x hx y hy h
    simp only [g, hsA x hx, hsA y hy, dif_pos] at h
    have := A.equivFin.injective (Fin.castLE_injective hAc h)
    simpa using this
  have h8 := length_le_lam s2 (fun x y hxy h => h2 x y hxy (h.trans s1)) h4 g hg
  rw [h6] at s3
  have h9 : S.length ≤ 2 * nl S := by
    have : k * S.length ≤ k * (2 * nl S) := by
      calc k * S.length ≤ nl S * (k + k * 1) := h7
        _ = k * (2 * nl S) := by ring
    exact Nat.le_of_mul_le_mul_left this hk
  have : (k + 1) * 1 * nl S = k * nl S + nl S := by ring
  omega

end DS.Low
