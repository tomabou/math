import FastLDMI.Audit.Dual.Common

/-!
# Records of the actual post-search branches

These constructors track the branch tags and the read of the size table.
In the moving case the latter determines the very mask inspected in the
common movement record.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive AfterRun (l : Limits) (E : Engine t m I K X) (z : Zone) (x : Node t m X) :
    Choice → Node t m X → Route m → Clock → Prop where
  | cut : AfterRun l E z x .cut x .cut (Clock.fields 1 1 0)
  | retry : AfterRun l E z x .retry x .again (Clock.fields 1 1 0)
  | special {v p}
      (sizes : E.call x .sizes v p)
      (tag : (E.select ⟨x.tree,v⟩).out.1 = .individual)
      (fy : Frame l E ⟨x.tree,v⟩) :
      AfterRun l E z x .choose ⟨x.tree,v⟩ (.special (E.select ⟨x.tree,v⟩).out.2)
        (E.selectionClock ⟨x.tree,v⟩ p)
  | common {v p y a}
      (sizes : E.call x .sizes v p)
      (tag : (E.select ⟨x.tree,v⟩).out.1 ≠ .individual)
      (fv : Frame l E ⟨x.tree,v⟩)
      (run : CommonRun l E z (E.select ⟨x.tree,v⟩).out.2 ⟨x.tree,v⟩ y a) :
      AfterRun l E z x .choose y .again (E.selectionClock ⟨x.tree,v⟩ p + a)

variable {tag : Choice}

theorem AfterRun.run (h : AfterRun l E z x tag y r a) : E.After z x tag y r a := by
  cases h with
  | cut => exact .cut
  | retry => exact .retry
  | special sizes tag => exact .choose (.special sizes tag)
  | common sizes tag _ run => exact .choose (.common sizes tag run.run)

theorem AfterRun.last (h : AfterRun l E z x tag y r a) (fx : Frame l E x) :
    Frame l E y := by
  cases h with
  | cut | retry => exact fx
  | special _ _ fv => exact fv
  | common _ _ _ t => exact t.last

inductive StageRun (l : Limits) (E : Engine t m I K X) (w : Window) :
    Node t m X → Node t m X → Route m → Clock → Prop where
  | go {x v y r a c}
      (initial : Frame l E x) (search : E.Search w.zone x v a)
      (fv : Frame l E v) (after : AfterRun l E w.zone v (E.next w x v).out y r c) :
      StageRun l E w x y r (a + Clock.value (E.next w x v) + c)

theorem StageRun.run (h : StageRun l E w x y r a) : E.Stage w x y r a := by
  cases h with | go _ t _ z => exact .go t z.run

theorem StageRun.last (h : StageRun l E w x y r a) : Frame l E y := by
  cases h with | go _ _ fv z => exact z.last fv

end FastLDMI.Audit.Dual
