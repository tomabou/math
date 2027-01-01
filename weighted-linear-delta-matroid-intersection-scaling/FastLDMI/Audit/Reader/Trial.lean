import FastLDMI.Audit.Reader.Header

/-! Only an actual successful derivation of the supplied trial can
produce the retained data. The tag annotations on the fields of the
stored labels are the representation invariant from HandleStorage.
There is no instruction to build a second label list. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift.Wrapper
open Lite Wire.Tagged

set_option synthInstance.maxSize 2600

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}
    {v : Face d D K} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}

universe u

def relay {A : Type u} (k : Slot) (p : A) : Straight A :=
  ⟨p,[.get k,.put k]⟩

def snapshot (v : Face d D K) : Straight (Face d D K) :=
  let a := relay .source v.sources
  let b := relay .live v.live
  let c := relay .ordinary v.ordinary
  let f := relay .color v.color
  let g := relay .labels v.labels
  let x := relay .diag v.diag
  ⟨⟨a.val,b.val,c.val,f.val,g.val,x.val,v.split,v.union⟩,
    a.text ++ b.text ++ c.text ++ f.text ++ g.text ++ x.text⟩

omit [Field K] [DecidableEq K] in
theorem snapshot_eq (v : Face d D K) : (snapshot v).val = v := rfl

omit [Field K] [DecidableEq K] in
theorem snapshot_time (v : Face d D K) (b : Stage → ℕ) :
    clock b (snapshot v).text = 12 := by
  simp [snapshot,relay,clock,actual]

omit [Field K] [DecidableEq K] in
theorem snapshot_calls (v : Face d D K) : calls (snapshot v).text = [] := by
  simp [snapshot,relay,calls]

abbrev Tables (d : Curve.Sizes) (K : Type) := Result (List (Numeric.Table d.capacity K))

/-- The scalar trial uses the table producer and installed kit.
No elapsed time or tentative answer is an input to that trial. -/
structure Visit (v : Face d D K) (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (s : Numeric.Service d.capacity V W K) where
  answer : Answer d D K
  tables : Tables d K
  kept : ResidentStore d D K
  trial : v.beginTrial v.load.value h short (v.port h short s) answer tables
  retained : kept.Represents v answer

omit [Field K] [DecidableEq K] in
theorem kept_unique {r t : ResidentStore d D K} {u : Answer d D K}
    (a : r.Represents v u) (b : t.Represents v u) : r = t := by
  cases r;cases t
  simp only [ResidentStore.Represents] at a b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a
  obtain ⟨rfl,rfl,rfl,rfl⟩ := b
  rfl

theorem Visit.unique (x y : Visit v h short s) : x = y := by
  rcases x with ⟨u,m,r,p,a⟩
  rcases y with ⟨u',m',r',p',a'⟩
  have f := (v.begin_iff h short _ _ _).mp p
  have g := (v.begin_iff h short _ _ _).mp p'
  obtain ⟨rfl,rfl⟩ := Hardware.Session.unique f g
  cases kept_unique a a'
  rfl

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
