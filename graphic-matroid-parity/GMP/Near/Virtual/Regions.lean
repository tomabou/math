import GMP.Near.Virtual.Build
import GMP.Near.Sample.Reorder

/-!
# The terminal pieces between retained vertices

A sampled leaf belongs to a retained vertex. Thus each terminal at a
fork contains no sampled occurrence and has at most twice the sampling
period in original occurrences.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample GMP.Search.Geometry

def whole (a : Tape) (u : ℕ) : GMP.Search.Geometry.Shape := (idAt a u,0)

def terminal (s : Store) (a c : Tape) (u : ℕ) (d : Bool) : GMP.Search.Geometry.Shape :=
  (Near.port s (idAt a u) d,idAt a (child c u d))

def strip (a : Tape) (u v : ℕ) : GMP.Search.Geometry.Shape := (idAt a u,idAt a v)

def Bounds (K : ℕ) (p : GMP.Search.Geometry.Shape) := p.1 ≤ K ∧ p.2 ≤ K

def ownsAt (s : Store) (a : Tape) (u : ℕ) := owns s (idAt a u)

variable {s : Store} {a l t q c : Tape} {R N K H G u v w i j r : ℕ}
  {z : Journal} {d : Bool} {y : Data}

theorem whole_iff (tree : Physical s N K H) :
    region s (whole a u) i ↔ ownsAt s a u i :=
  ⟨And.left,fun own => ⟨own,owns_zero tree.toLayout i⟩⟩

theorem null_iff (reg : Registry s R N K H a) : idAt a 0 = 0 :=
  congrArg Prod.snd reg.null

theorem ownsAt.live (o : ownsAt s a u i) (reg : Registry s R N K H a) : Live a u := by
  intro none
  unfold ownsAt at o
  rw [none] at o
  exact owns_zero reg.tree.toLayout _ o

theorem Above.owns (p : Above s a u v) (o : ownsAt s a v i) : ownsAt s a u i := p.2.owns o

theorem Binary.whole_bound (h : Binary s a R N K H z c) (hu : Live a u) :
    Bounds K (whole a u) := ⟨(h.reg.valid hu).2.2,Nat.zero_le _⟩

theorem Binary.terminal_bound (h : Binary s a R N K H z c) (hu : Live a u)
    (big : N < idAt a u) (d : Bool) : Bounds K (terminal s a c u d) := by
  refine ⟨(h.reg.tree.port (h.reg.valid hu).2 big d).1.2,?_⟩
  change idAt a (child c u d) ≤ K
  rcases Nat.eq_zero_or_pos (child c u d) with eq|pos
  · rw [eq,null_iff h.reg]
    exact Nat.zero_le _
  exact (h.reg.valid (h.child_live pos)).2.2

theorem Binary.child_inside (h : Binary s a R N K H z c)
    (o : ownsAt s a (child c u d) i) :
    owns s (Near.port s (idAt a u) d) i := by
  have ne := h.reg.positive (o.live h.reg)
  exact (((h.get ne).mp rfl).port h.toLinked).2.owns o

theorem Binary.port_iff (h : Binary s a R N K H z c) :
    owns s (Near.port s (idAt a u) d) i ↔
      region s (terminal s a c u d) i ∨ ownsAt s a (child c u d) i := by
  constructor
  · intro o
    by_cases inside : ownsAt s a (child c u d) i
    · exact .inr inside
    exact .inl ⟨o,inside⟩
  exact fun p => p.elim And.left h.child_inside

theorem Binary.split (h : Binary s a R N K H z c) (hu : Live a u) (big : N < idAt a u) :
    ownsAt s a u i ↔ ∃ d,
      region s (terminal s a c u d) i ∨ ownsAt s a (child c u d) i := by
  constructor
  · intro o
    exact ⟨_,h.port_iff.mp ((h.reg.tree.direction (h.reg.valid hu).2 big _).mpr ⟨o,rfl⟩)⟩
  rintro ⟨d,p⟩
  exact ((h.reg.tree.direction (h.reg.valid hu).2 big d).mp (h.port_iff.mpr p)).1

theorem Binary.terminal_inside (h : Binary s a R N K H z c) (hu : Live a u)
    (big : N < idAt a u) (o : region s (terminal s a c u d) i) : ownsAt s a u i :=
  (h.split hu big).mpr ⟨d,.inl o⟩

theorem Binary.sparse (h : Binary s a R N K H z c)
    (book : Ledger s t R N K H G a) (hu : Live a u)
    (big : N < idAt a u) (d : Bool) :
    Sparse s t G (owner a u) (Near.port s (idAt a u) d) (idAt a (child c u d)) := by
  intro e mark own
  have valid := h.reg.valid hu
  have p := h.reg.tree.port valid.2 big d
  have he := h.reg.tree.valid p.1 own
  obtain ⟨v,hv,eq,leaf⟩ := book.covers valid.1 (chosen_leaf h.reg.tree he mark)
  have anc := (h.reg.tree.owns_leaf he).mp own
  rw [← leaf] at anc
  have up := (h.descend hu hv big eq.symm anc).2.2
  rw [leaf] at up
  exact (h.reg.tree.owns_leaf he).mpr up

theorem Built.few (h : Built s t q R N K H G y) (x : Reordered l t)
    (hu : Live y.1 u) (big : N < idAt y.1 u) (d : Bool) :
    Few l (owner y.1 u) (region s (terminal s y.1 y.2.2.2 u d)) (G+G) :=
  x.few ((h.binary.sparse h.book hu big d).small h.book.order h.book.pos)

end GMP.Near.Virtual
