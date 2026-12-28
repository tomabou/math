import GMP.Panels.Decoder.TourStroke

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

variable (showing : Realizes G (onTree s h.roots) rot rank)
    {j d : Fin (2*p)}

theorem side_value (on : E.tree s j = true) (d : Fin (2*p)) (b : Bool) :
    (E.stroke showing).bit j (E.key n rank d b) =
      if Tour.side rank (endsOf (E.node n j) false) (endsOf (E.node n j) true)
          (endsOf (E.node n d) b) then 1 else 0 := by
  have eq : (E.stroke showing).inside j (E.key n rank d b) ↔
      Tour.side rank (endsOf (E.node n j) false) (endsOf (E.node n j) true)
        (endsOf (E.node n d) b) := by
    simp only [Stroke.inside,stroke,on,true_and,lo,hi,key,side,endsOf,node,input_at,endAt]
    omega
  simp only [Stroke.bit,eq]

theorem field_coord (B : (E.stroke showing).Pins) (on : E.tree s j = true)
    (off : E.tree s d = false) :
    B.fragment.F j d =
      Tour.coord rank (endsOf (E.node n j) false) (endsOf (E.node n j) true)
        (endsOf (E.node n d) false) (endsOf (E.node n d) true) := by
  have other : (E.stroke showing).tree d = false := off
  rw [B.field,other,ite_eq_right Bool.false_ne_true,coord,side_bit,side_bit,
    ← E.side_value showing on d false,← E.side_value showing on d true]
  change (E.stroke showing).bit j (E.lo n rank d) +
    (E.stroke showing).bit j (E.hi n rank d) = _
  unfold lo hi
  rcases le_total (E.key n rank d false) (E.key n rank d true) with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,add_comm]

theorem cross_value (B : (E.stroke showing).Pins) (on : E.tree s j = true)
    (off : E.tree s d = false) :
    B.fragment.K j d = h.K0 (E.node n j) (E.node n d) := by
  rw [Fragment.K,B.no_row off,add_zero,E.field_coord showing B on off]
  change _ = Refresh.setup G s (E.node n j) (E.node n d)
  rw [initial_eq h.initial]
  exact (displayed (x:=E.node n j) (y:=E.node n d) (Finset.Subset.refl h.roots) h.initial showing on off (by trivial)).symm

theorem coupling (B : (E.stroke showing).Pins) (j d : Fin (2*p)) :
    B.fragment.K j d = h.K0 (E.node n j) (E.node n d) := by
  by_cases same : E.tree s j = E.tree s d
  · have zero : h.K0 (E.node n j) (E.node n d) = 0 :=
      (initial_frame h.initial).zero same
    rw [zero,Fragment.K]
    cases u : E.tree s j
    · rw [B.no_row u,B.no_row (same.symm.trans u),zero_add]
    rw [B.no_col u,B.no_col (same.symm.trans u),zero_add]
  cases u : E.tree s j
  · have v : E.tree s d = true := by cases v : E.tree s d <;> simp_all
    rw [h.K0_symm,← E.cross_value showing B v u,Fragment.K,Fragment.K,add_comm]
  have v : E.tree s d = false := by cases v : E.tree s d <;> simp_all
  exact E.cross_value showing B u v

end Schedule

end GMP.Panels.Decoder
