import GMP.Near.Cascade.Merge.Page

/-!
# A scalar merge pass with append-only output
-/

namespace GMP.Near.Cascade.Merge

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Job := Source × Page
abbrev Params := Source × ℕ × ℕ
abbrev Call := ℕ × Params × Page

def getSizes (x : Source) := sizes x

def readHeads (y : Job × Sizes) :=
  let x := y.1.1
  let a := y.1.2
  let v := y.2
  let e := queryKey (x.1,x.2.1,x.2.2.1,v.1)
  let l := x.2.2.2.1
  let r := x.2.2.2.2
  (e,even (keysAt a l) l.2 v.2.1,even (keysAt a r) r.2 v.2.2)

def readStep (z : Call) :=
  let x := z.2.1.1
  let a := z.2.2
  let v := rows a z.2.1.2.1 z.1
  let n := getSizes x
  let h := readHeads ((x,a),v.2)
  stepAt (n,v.2,h)

def header (x : Job) := (x.2.size,count x.1)

variable {F : Type} [Field F] [DecidableEq F]

def sizesFormula : Formula F getSizes := by fixed_formula

def headsFormula : Formula F readHeads := by fixed_formula [keyFormula (F := F)]

def nextFormula : Formula F readStep := by
  fixed_formula [sizesFormula (F := F),headsFormula (F := F),stepFormula (F := F)]

def headerFormula : Formula F header := by fixed_formula

def tick (p : Formula F readStep) (i : ℕ) (x : Params) (a : Page) :=
  Cost.bind (p.run (i,x,a)) fun v => appendCell (a,v)

def merge (p : Formula F header) (q : Formula F readStep) (x : Job) :=
  Cost.bind (p.run x) fun n => loop n.2 (fun i => tick q i (x.1,n)) x.2

variable (F) in
def run := merge (headerFormula (F := F)) nextFormula

theorem tick_checked (p : Formula F readStep) :
    Checked F (fun z : Call => keep z.2.1 (tick p z.1 z.2.1 z.2.2)) := by
  have add : Checked F (appendCell (Y := Node)) :=
    .appendCell (.scalar (.pair .index (.pair .index (.pair .index .index))))
  have perm : Move F (fun z : Call × Node => (z.1.2.1,z.1.2.2,z.2)) :=
    .comp (.split .snd .arg) .assoc
  unfold tick
  exact letKeep p.check (.input perm (.frame add))

theorem merge_checked (p : Formula F header) (q : Formula F readStep) :
    Checked F (fun z : Job => keep z.1 (merge p q z)) := by
  have body := checkedLoop (n := fun p : Params => p.2.2) (body := tick q)
    (.snd (.snd .arg)) (tick_checked q)
  unfold merge
  apply letKeep p.check
  exact .input swapLast (.output body (.split .fst .arg))

theorem checked : Checked F (fun z : Job => keep z.1 (run F z)) :=
  merge_checked headerFormula nextFormula

theorem readStep_eq (i : ℕ) (x : Params) (a : Page) :
    readStep (i,x,a) = next (streams x.1 a) (sizes x.1) (rows a x.2.1 i) := rfl

theorem tick_eq (p : Formula F readStep) (i : ℕ) (x : Params) (a : Page) :
    let z := tick p i x a
    z.1 = a.push (next (streams x.1 a) (sizes x.1) (rows a x.2.1 i)) ∧
      z.2 = (p.run (i,x,a)).2+5 := by
  simp only [tick,Cost.bind,appendCell,p.value,readStep_eq]
  exact ⟨trivial,trivial⟩

end GMP.Near.Cascade.Merge
