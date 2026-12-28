import GMP.Near.Cascade.Directory.Commit
import GMP.Near.Cascade.Directory.Volume

/-!
# Checked postorder merge instructions

At a leave event, the scalar header records both child spans, the
current end of the page and the exact length about to be appended.
The merge retains its source and consumes the current page.
-/

namespace GMP.Near.Cascade.Directory

open GMP.Cost GMP.Near.Fixed GMP.Near.Route GMP.Reduction.ArrayCode

abbrev Call := ℕ × Context × State
abbrev Header := Bool × ℕ × Merge.Span × Merge.Span × Merge.Span
abbrev Instruction := Call × Header

def header (v : Call) : Header :=
  let z := v.2.1
  let w := v.2.2
  let r := focus z v.1
  let l := span w.2 (child z r false)
  let t := span w.2 (child z r true)
  let n := length z.e r+l.2/2+t.2/2
  (enabled z v.1,r,l,t,w.1.size,n)

def invoke (p : Merge.Job → Run Merge.Page) (u : Instruction) :=
  let w := u.1.2.2
  let z := u.1.2.1
  let r := u.2.2.1
  let spec := (z.y,z.e,r,u.2.2.2.1,u.2.2.2.2.1)
  Cost.bind (p (spec,w.1)) fun b =>
  keep b (Cost.write w.2 r u.2.2.2.2.2)

def dispatch (p : Merge.Job → Run Merge.Page) (u : Instruction) :=
  branch (ret u.2.1) (fun _ => invoke p u) (fun _ => ret u.1.2.2)

variable {F : Type} [Field F] [DecidableEq F]

def headerFormula : Formula F header := by fixed_formula

def tick (q : Formula F header) (p : Merge.Job → Run Merge.Page) (i : ℕ)
    (z : Context) (w : State) :=
  Cost.bind (q.run (i,z,w)) fun v => dispatch p ((i,z,w),v)

variable (F) in
def body := tick (headerFormula (F := F)) (Merge.run F)

abbrev Memo := (Slice × Atlas) × Spans × Merge.Span

theorem checkedInvoke {p : Merge.Job → Run Merge.Page}
    (ok : Checked F (fun u => keep u.1 (p u))) :
    Checked F (fun y => keep y.1.2.1 (invoke p y)) := by
  have initialMove : Move F (fun u : Instruction =>
      ((u.1.2.1.1,u.1.2.2.2,u.2.2.2.2.2),
        (u.1.2.1.2.1,u.1.2.1.2.2,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1),u.1.2.2.1)) := by
    certify_cost
  have before : Move F (fun z : Memo × Merge.Source × Merge.Page =>
      (((z.1.1,z.2.1.1,z.2.1.2.1),z.2.2),z.1.2.1)) := by certify_cost
  have out := Checked.update (.pair .index .index) before
    (.fst (.snd (.snd (.fst (.snd .arg))))) (.snd (.snd (.fst .arg)))
  exact .pipe (.input initialMove (.frame ok)) (.output out .assoc)

theorem checkedDispatch {p : Merge.Job → Run Merge.Page}
    (ok : Checked F (fun u => keep u.1 (p u))) :
    Checked F (fun y => keep y.1.2.1 (dispatch p y)) :=
  branchKeep (z := fun u : Instruction => ret u.1.2.2) (.value .bit (.fst (.snd .arg))) (checkedInvoke ok) (.value (.comp .fst .snd))

theorem checkedTick (q : Formula F header) {p : Merge.Job → Run Merge.Page}
    (ok : Checked F (fun u => keep u.1 (p u))) :
    Checked F (fun z : Call => keep z.2.1 (tick q p z.1 z.2.1 z.2.2)) :=
  letKeep q.check (checkedDispatch ok)

theorem checkedBody : Checked F (fun z : Call => keep z.2.1 (body F z.1 z.2.1 z.2.2)) :=
  checkedTick headerFormula Merge.checked

end GMP.Near.Cascade.Directory
