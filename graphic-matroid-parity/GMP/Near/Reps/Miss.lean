import GMP.Near.Reps.Prime

/-!
# Why the cross-edge test is sufficient

Fix one candidate product and a local exclusion. If no admissible
cross edge distinguishes the two raw parities, the parity is
constant on all admissible leaves of its fifth-axis tree.
-/

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Cost

def Allowed (d : Chart) (p : Palette) (x : ℕ) (u : Node) (i : ℕ) :=
  Inside d p u i ∧ hue p i ≠ x

def Flat (d : Chart) (p : Palette) (x : ℕ) (α : ℕ → Bool) (u : Node) :=
  ∀ i j, Allowed d p x u i → Allowed d p x u j → α i = α j

def Quiet (R : Reports) (p : Palette) (x : ℕ) (α : ℕ → Bool) (a : ℕ) :=
  ∀ i j, Witness R p false a i j → hue p i ≠ x → hue p j ≠ x → α i = α j

variable {d : Chart} {t : Sparse} {Q : Request} {p : Palette} {R : Reports}
  {u : Node} {i j x : ℕ} {q : Picks} {α : ℕ → Bool}

theorem Allowed.split (a : Allowed d p x u i) (pos : 0 < u.2.1) :
    Allowed d p x (left u) i ∨ Allowed d p x (right u) i := by
  rcases (covers_child pos).mp a.1.2.1 with h|h
  · exact Or.inl ⟨⟨a.1.1,h,a.1.2.2⟩,a.2⟩
  exact Or.inr ⟨⟨a.1.1,h,a.1.2.2⟩,a.2⟩

theorem Allowed.rep (a : Allowed d p x u i) (s : Summary d p u q) :
    ∃ j, Has q j ∧ Allowed d p x u j := by
  obtain ⟨j,h,n⟩ := s.choose i a.1 x a.2
  exact ⟨j,h,s.inside j h,n⟩

theorem Flat.bottom (h : u.2.1 = 0) : Flat d p x α u := by
  intro i j a b
  exact congrArg α (((at_bottom h).mp a.1.2.1.2).trans ((at_bottom h).mp b.1.2.1.2).symm)

theorem Flat.bridge (g : Cache d p t Q R) (valid : Cell.Legal d.1 u)
    (pos : 0 < u.2.1) (quiet : Quiet R p x α (number d.1 u.1))
    (l : Flat d p x α (left u)) (r : Flat d p x α (right u))
    (a : Allowed d p x (left u) i) (b : Allowed d p x (right u) j) : α i = α j := by
  obtain ⟨h,k⟩ := valid.children pos
  obtain ⟨i',hi,w⟩ := a.rep (g.data _ h).summary
  obtain ⟨j',hj,v⟩ := b.rep (g.data _ k).summary
  have same := quiet i' j' ((g.data _ valid).cross pos i' j' hi hj) w.2 v.2
  exact (l _ _ a w).trans (same.trans (r _ _ v b))

theorem Flat.combine (g : Cache d p t Q R) (valid : Cell.Legal d.1 u)
    (pos : 0 < u.2.1) (quiet : Quiet R p x α (number d.1 u.1))
    (l : Flat d p x α (left u)) (r : Flat d p x α (right u)) : Flat d p x α u := by
  intro i j a b
  rcases a.split pos with ai|ai <;> rcases b.split pos with bj|bj
  · exact l _ _ ai bj
  · exact bridge g valid pos quiet l r ai bj
  · exact (bridge g valid pos quiet l r bj ai).symm
  exact r _ _ ai bj

theorem Cache.flat (g : Cache d p t Q R) (valid : Cell.Legal d.1 u)
    (quiet : Quiet R p x α (number d.1 u.1)) : Flat d p x α u := by
  induction h : u.2.1 generalizing u with
  | zero => exact Flat.bottom h
  | succ n ih =>
    have pos := Nat.pos_of_ne_zero (by omega : u.2.1 ≠ 0)
    obtain ⟨l,r⟩ := valid.children pos
    exact Flat.combine g valid pos quiet
      (ih l quiet (by simp only [left,left_height,h,Nat.add_sub_cancel]))
      (ih r quiet (by simp only [right,right_height,h,Nat.add_sub_cancel]))

end GMP.Near.Reps

/-!
# Combining the two negative answers
-/

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Cost
open GMP.Near.Bins (Cuts cut)

def Eligible (d : Chart) (p : Palette) (x : ℕ) (P : ℕ → Prop) (i : ℕ) :=
  i < Cell.length d ∧ 0 < hue p i ∧ hue p i ≠ x ∧ P i

def Free (d : Chart) (c : Cuts) (a : ℕ) := Cold d c (productAt d.1 a)

structure Inference (d : Chart) (c : Cuts) (α : ℕ → Bool) (P : ℕ → Prop) : Prop where
  chart : Proper d
  cuts : ∀ j < c.size, (cut c d.2.2 j).1 < 4
  same : ∀ i < Cell.length d, ∀ j < Cell.length d, Alike d c i j → α i = α j → P i → P j
  differ : ∀ i < Cell.length d, ∀ j < Cell.length d, Alike d c i j → α i ≠ α j → P i ∨ P j

def NoEdge (d : Chart) (c : Cuts) (R : Reports) (p : Palette) (x : ℕ) (α : ℕ → Bool) :=
  ∀ a, Free d c a → Quiet R p x α a

def NoRep (R : Reports) (p : Palette) (x : ℕ) (P : ℕ → Prop) :=
  ∀ a i, Witness R p true a i i → hue p i ≠ x → ¬P i

variable {d : Chart} {c : Cuts} {t : Sparse} {p : Palette} {R : Reports}
  {i j x a : ℕ} {P : ℕ → Prop} {α : ℕ → Bool}

theorem At.rank (h : At d p a i) : Cell.rank (point d i) (productAt d.1 a) := by
  obtain ⟨q,g,e,u⟩ := h.2.2
  rw [← e,g.recover]
  exact u

theorem Inference.alike (m : Inference d c α P) (ha : Free d c a)
    (hi : At d p a i) (hj : At d p a j) : Alike d c i j :=
  Cold.alike ha m.chart m.cuts hi.1 hj.1 hi.rank hj.rank

theorem Inference.edge (m : Inference d c α P) (ha : Free d c a)
    (hi : At d p a i) (hj : At d p a j) (diff : α i ≠ α j) : P i ∨ P j :=
  m.differ _ hi.1 _ hj.1 (m.alike ha hi hj) diff

theorem Inference.miss (m : Inference d c α P)
    (h : Cache d p t (Requested d c) R)
    (e : NoEdge d c R p x α) (r : NoRep R p x P) (i : ℕ) : ¬Eligible d p x P i := by
  rintro ⟨hi,pos,n,yes⟩
  obtain ⟨j,hj,inside,cold⟩ := cover m.chart c hi
  let q := product d c j
  let u : Node := (q,root d.1)
  have legal : Cell.Legal d.1 u := ⟨valid_product m.chart c j,m.chart.exact.top⟩
  have free : Free d c (number d.1 q) := by
    unfold Free
    rw [show productAt d.1 (number d.1 q) = q from legal.1.recover]
    exact cold
  have a : Allowed d p x u i :=
    ⟨⟨hi,⟨inside,m.chart.exact.inside (hi.trans_le m.chart.room)⟩,pos⟩,n⟩
  have z := h.data u legal
  obtain ⟨l,pick,b⟩ := a.rep z.summary
  have eq := h.flat legal (e _ free) i l a b
  have alike := cold.alike m.chart m.cuts hi b.1.1 inside b.1.2.1.1
  have w := z.reps rfl ⟨j,hj,rfl⟩ l pick
  exact r _ l w b.2 (m.same _ hi _ b.1.1 alike eq yes)

end GMP.Near.Reps
