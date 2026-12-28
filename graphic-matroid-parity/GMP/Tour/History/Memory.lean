import GMP.Tour.Compose

/-!
# Ownership of completed translation directories

Removing a slot swaps it with two fresh empty arrays. The callback is
required to return the exact slot and books. They are exchanged again,
which restores even the temporary hole. Thus the borrowed directory
does not alias any reference still in use.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Store := Array Atlas

def empty : Atlas := (#[],#[])

def entry (a : Store) (i : ℕ) := a[i]?.getD empty

def fresh (_ : Unit) : Run Atlas :=
  Cost.bind (newArray ()) fun x =>
  Cost.bind (newArray ()) fun y => ret (x,y)

def openSlot (z : ℕ × Store) :=
  Cost.bind (fresh ()) fun x => exchangeCell (z.1,z.2,x)

def closeSlot (z : ℕ × Store × Atlas) :=
  Cost.bind (exchangeCell z) fun x => ret x.1

def borrow {Y : Type} (a : Store) (i : ℕ) (f : Store → Atlas → Run Y) : Run Y :=
  Cost.bind (openSlot (i,a)) fun p =>
  Cost.bind (f p.1 p.2) fun y =>
  Cost.bind (closeSlot (i,p)) fun _ => ret y

section Syntax

variable {F : Type}

theorem tileCell : Cell F Tile := .scalar (.pair .index (.pair .index .index))

theorem atlasCell : Cell F Atlas := .pair (.ref tileCell) (.ref tileCell)

variable [Field F] [DecidableEq F]

theorem checkedAppend : Checked F (Cost.appendCell (Y := Atlas)) := .appendCell atlasCell

theorem checkedEmpty : Checked F (Cost.newArray (Y := Atlas)) := .newArray atlasCell

theorem checkedFresh : Checked F fresh := by
  have head : Checked F (Cost.newArray (Y := Tile)) := .newArray tileCell
  exact .pipe head (.invoke .unit (.lit .unit ()) head (.value .arg))

theorem checkedOpen : Checked F openSlot := by
  exact .invoke .unit (.lit .unit ()) checkedFresh (.input .assoc (.exchangeCell atlasCell))

theorem checkedClose : Checked F closeSlot := by
  certify_cost [Checked.exchangeCell (atlasCell (F := F))]

end Syntax

theorem open_eq (a : Store) (i : ℕ) (ok : i < a.size) :
    openSlot (i,a) = ((a.setIfInBounds i empty,entry a i),14) := by
  simp [openSlot,Cost.bind,fresh,newArray,exchangeCell,ok,empty,entry,Array.setIfInBounds,ret]

theorem close_eq (a : Store) (x : Atlas) (i : ℕ) (ok : i < a.size) :
    closeSlot (i,a,x) = (a.setIfInBounds i x,6) := by
  simp [closeSlot,Cost.bind,ret,exchangeCell,ok,Array.setIfInBounds]

theorem restore (a : Store) (i : ℕ) :
    (closeSlot (i,(openSlot (i,a)).1)).1 = a := by
  by_cases lt : i < a.size
  · rw [open_eq _ _ lt,close_eq _ _ _ (by simp [lt])]
    simp [entry,Array.setIfInBounds,lt]
  simp [closeSlot,openSlot,Cost.bind,exchangeCell,lt,ret]

theorem borrow_eq {Y : Type} (a : Store) (i : ℕ) (f : Store → Atlas → Run Y) (ok : i < a.size) :
    let z := f (a.setIfInBounds i empty) (entry a i)
    borrow a i f = (z.1,z.2+23) := by
  rw [borrow,open_eq _ _ ok]
  simp only [Cost.bind,close_eq _ _ _ (show i < (a.setIfInBounds i empty).size by simp [ok]),ret]
  exact Prod.ext rfl (by dsimp; omega)

theorem checkedBorrow {E Y F : Type} [Field F] [DecidableEq F]
    {i : E → ℕ} {f : E → Store → Atlas → Run Y} (hi : View F i)
    (hf : Checked F (fun z : E × Store × Atlas => keep z (f z.1 z.2.1 z.2.2))) :
    Checked F (fun z : E × Store => keep z (borrow z.2 (i z.1) (f z.1))) := by
  let start := fun z : E × Store => Cost.frame openSlot (z.1,i z.1,z.2)
  let stop := fun z : (E × Store × Atlas) × Y =>
    Cost.bind (Cost.frame closeSlot ((z.1.1,z.2),i z.1.1,z.1.2)) fun t =>
      ret ((t.1.1,t.2),t.1.2)
  have start_ok : Checked F start := by
    have mv : Move F (fun z : E × Store => (z.1,i z.1,z.2)) :=
      .comp (.split (.save .index hi) .arg) .assoc
    exact .input mv (.frame checkedOpen)
  have stop_ok : Checked F stop := by
    have mv : Move F (fun z : (E × Store × Atlas) × Y => ((z.1.1,z.2),i z.1.1,z.1.2)) := by
      have m : Move F (fun z : (E × Store × Atlas) × Y => ((z.1.1,z.2),z.1.2)) := by
        certify_cost
      exact .comp m (.comp (.split (.save .index (.comp (.fst .arg) hi)) .arg) .assoc)
    exact .pipe (.input mv (.frame checkedClose)) (.value (by certify_cost))
  have run := Checked.pipe start_ok (Checked.pipe hf stop_ok)
  apply Eq.mp (congrArg (fun g => Checked F g) _) run
  funext z
  simp only [start,stop,Cost.bind,keep,frame,restore,ret,borrow]

end GMP.Tour.History
