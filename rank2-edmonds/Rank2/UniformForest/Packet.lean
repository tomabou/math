import Rank2.UniformForest.Law
import Rank2.UniformForest.Awake
import Rank2.Forest.RebuildShape

/-! A compact output record for the whole preparation pass preceding
the final exterior screening. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}
variable {T : Rebuild.Task A d m p} {G : Rebuild.Kit d m}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {E : Support m} {s : Pointers E p} {x : Activation.Spots m p}
    {u : Mail m p} {law : Law J}

structure Packet (law : Law J) (s : Pointers E p) (f : I → Fin p) where
  found : Found J
  notes : Notes m p
  data : Coded (J.post law.proper found.val) notes
  update : Activation.Stamp Y s (Rebuild.map f)
  permit : Outline.Permit J update.view (J.post law.proper found.val)
  scan : Outline.Packet permit

namespace Packet

noncomputable def shape (v : Packet law s f) : Draft.Shape J :=
  Outline.shape v.permit v.scan

theorem loyal (v : Packet law s f) : v.shape.draft.Loyal :=
  law.loyal (J.posted law.proper v.found.val) _ rfl

end Packet

/-- The branch test itself has already been paid for by
`Activation.build` when preparing the monotonicity flags. -/
@[macro_inline] def either {I : Type} {α : Type} {V : I → Wire} {q : Flow A V}
    {v : α → I} {P : Prop} (t : Bool) (ht : t=true ↔ P)
    (l : P → FF' q v c b) (r : ¬P → FF' q v c b) : FF' q v c b where
  run h x := if hu : t=true then (l (ht.mp hu)).run h x else (r (mt ht.mpr hu)).run h x
  ok := by
    intro K _ _ N h x y hx
    by_cases hu : t=true
    · rw [dite_eq_left hu]
      exact (l (ht.mp hu)).ok h hx
    · rw [dite_eq_right hu]
      exact (r (mt ht.mpr hu)).ok h hx
  same := by
    intro K _ _ h g x
    by_cases hu : t=true
    · simp only [dite_eq_left hu]
      exact (l (ht.mp hu)).same h g x
    · simp only [dite_eq_right hu]
      exact (r (mt ht.mpr hu)).same h g x

end Exterior
end Rank2.UniformForest
