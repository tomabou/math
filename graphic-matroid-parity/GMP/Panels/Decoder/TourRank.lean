import GMP.Panels.Decoder.Scheduled

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

namespace Schedule

variable (E : Schedule p R)


open GMP.Tour GMP.Refresh

noncomputable def key (n : ℕ) (rank : ℕ → ℕ) (j : Fin (2*p)) (b : Bool) :=
  rank (arc (n+1) (Tree.slot (E.edge j)) b)

noncomputable def lo (n : ℕ) (rank : ℕ → ℕ) (j : Fin (2*p)) :=
  min (E.key n rank j false) (E.key n rank j true)

noncomputable def hi (n : ℕ) (rank : ℕ → ℕ) (j : Fin (2*p)) :=
  max (E.key n rank j false) (E.key n rank j true)

variable (showing : Realizes G (onTree s h.roots) rot rank) {j d : Fin (2*p)} {b c : Bool}

theorem arc_bound (n : ℕ) (j : Fin (2*p)) (b : Bool) :
    arc (n+1) (Tree.slot (E.edge j)) b < room n m := by
  have := Tree.slot_lt (E.edge j)
  unfold arc room
  cases b <;> simp <;> omega

include showing

theorem keys (eq : E.key n rank j b = E.key n rank d c) : j = d ∧ b = c := by
  have same := showing.ordered.inj _ (E.arc_bound n j b) _ (E.arc_bound n d c) eq
  have q := arc_inj.mp same
  exact ⟨E.edge_inj (Tree.slot_injective q.1),q.2⟩

theorem proper (j : Fin (2*p)) : E.lo n rank j < E.hi n rank j := by
  have ne : E.key n rank j false ≠ E.key n rank j true :=
    fun eq => Bool.false_ne_true (E.keys showing eq).2
  unfold lo hi
  omega

theorem disjoint (ne : j ≠ d) :
    E.lo n rank j ≠ E.lo n rank d ∧ E.hi n rank j ≠ E.hi n rank d ∧
      E.lo n rank j ≠ E.hi n rank d := by
  have diff (b c) : E.key n rank j b ≠ E.key n rank d c :=
    fun eq => ne (E.keys showing eq).1
  have e := diff false false
  have f := diff true false
  have g := diff false true
  have k := diff true true
  unfold lo hi
  omega

end Schedule

end GMP.Panels.Decoder

