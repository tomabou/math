import NR53.SlotRunQueries

/-! Access the legacy survey through scalar queries on the compressed library. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def parent (z : Library F) (o i : ℕ) :=
  if touches z.1.file o i then z.1.old o i else z.1.file.root i
def valueAt (z : Library F) (o i : ℕ) := (prefixAt z.1.fast i o).1.2
def liveAt (z : Library F) (o i : ℕ) := (recordAt (z,o,i)).head.1
def strong (z : Library F) (o i : ℕ) := decide (parent z o i = i) && liveAt z o i
def staysAt (z : Library F) (o i : ℕ) := strong z o i && z.1.same o i
def testAt (z : Library F) (o i : ℕ) :=
  strong z o i && decide (z.1.after o (center z.1.file o i) < z.1.before o i*2)

structure Accurate (z : Library F) (p : ℕ) (tip : Mem ℕ) : Prop where
  fresh : z.1.fast = cache z.1.file z.1.fast.1.1.2
  good : Good z.1.file z.1.fast.1.1.2
  root : Roots z.1.file
  nested : Nested z.1.file
  row : z.1.file.rows ≤ z.1.file.width
  slots : ∀ o ≤ z.1.file.count, ∀ i < z.1.file.width, slotAt (z,o,i) = act z.1.file p tip o i
  counts : ∀ o < z.1.file.count, ∀ i, z.1.before o i = (event z.1.file p tip o).bind.1.before i ∧
    z.1.after o i = (event z.1.file p tip o).bind.1.after i

theorem Fits.accurate {y : Start F} (g : Fits y) : Accurate (build y) y.2.1 y.2.2 := by
  refine ⟨g.fresh,g.good,g.root,g.nested,g.row,fun _ h _ e => g.correct h e,?_⟩
  intro o h i
  have u := (available g.good g.nested g.root g.row).pre y.2.1 y.2.2 h
  change (((reports y.1).1 o).1 i).1 = _ ∧ (((reports y.1).1 o).2 i).1 = _
  constructor
  · exact (congrArg (fun q : Cache F => (((reports q).1 o).1 i).1) g.fresh).trans
      (congrArg (fun t => (t i).1) u.1)
  exact (congrArg (fun q : Cache F => (((reports q).1 o).2 i).1) g.fresh).trans
    (congrArg (fun t => (t i).1) u.2)

namespace Accurate
variable {z : Library F} (g : Accurate z p tip)
include g

theorem earlier (h : o ≤ z.1.file.count) (e : i < z.1.file.width) :
    prefixAt z.1.fast i o = Fast.state z.1.file i o :=
  (congrArg (fun q : Cache F => prefixAt q i o) g.fresh).trans (g.good.prefix_value e h)

theorem old (h : o < z.1.file.count) (e : i < z.1.file.width) :
    parent z o i = (event z.1.file p tip o).bind.1.old i := by
  rw [old_eq _ _ _ e,parent,Plan.old,g.earlier h.le e];rfl

theorem live (h : o < z.1.file.count) (e : i < z.1.file.width) :
    liveAt z o i = (event z.1.file p tip o).bind.1.live i := by
  rw [live_eq _ _ _ e,← g.slots _ h.le _ e];rfl

theorem stays (h : o < z.1.file.count) (e : i < z.1.file.width) :
    staysAt z o i = (event z.1.file p tip o).bind.1.stays i := by
  rw [staysAt,strong,Plan.same,g.old h e,g.live h e,(g.counts o h i).1,(g.counts o h i).2];rfl

theorem test (h : o < z.1.file.count) (e : i < z.1.file.width) :
    testAt z o i = (event z.1.file p tip o).bind.1.test i := by
  rw [testAt,strong,g.old h e,g.live h e,← now_eq p tip _ e,(g.counts o h i).1,
    (g.counts o h _).2];rfl

end Accurate

end NR53.Branched.Restitch.Slim
