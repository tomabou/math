import FastLDMI.Audit.Field.Literals

/-! Clipping uses the two old array widths. The destination has an
explicit pair of instructions supplying its new widths. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Program

variable {F A : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
  {D R : Nat → Prop} {m n k u v a b c r h : Nat}

theorem resize_ok {p : Program F A (Bound u)} {q : Program F A (Bound v)}
    {x : Program F A (Mat F m n)} (dm : D m) (dn : D n)
    (hp : supplied D R p) (hq : supplied D R q) (hx : supplied D R x) :
    supplied D R (resize p q x) := by
  refine ⟨⟨⟨hp,hq⟩,hx,dn,True.intro⟩,?_⟩
  repeat' first | exact True.intro | exact dm | exact dn | constructor

theorem pad_ok (w : Tables Int a b c r)
    (dm : D m) (dn : D n) (dk : D k) (ra : R a) (rb : R b) (rc : R c) (rr : R r) :
    supplied D R (padded (F := F) w m n k h) := by
  refine ⟨True.intro,load_ok ra rb rc rr w,?_,?_⟩
  · apply resize_ok dm dk <;> exact ⟨True.intro,True.intro⟩
  · apply resize_ok dk dn <;> exact ⟨True.intro,True.intro⟩

end FastLDMI.Audit.FieldCheck
