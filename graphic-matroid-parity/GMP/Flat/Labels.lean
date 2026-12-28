import GMP.Flat.Mark

/-! # Recording the first usable copies and their endpoints -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {F E : Type} [Field F] [DecidableEq F]

def getPickup : DigitCode F pickup :=
  Formula.read .index (.fst .arg) (.snd .arg) (.lit .index 0)

def planFlagLabels :
    Plan F (fun z : Input × Array ℕ => keep z.1 (flagLabels z.1 z.2)) := by
  unfold flagLabels
  apply saveBind
  · exact .size (.snd .arg)
  have src : Borrow F (fun z : (Input × Array ℕ) × ℕ => (z.1.1.2,z.1.2)) :=
    .pair (.snd (.fst (.fst .arg))) (.snd (.fst .arg))
  have code := planMark (n := fun z : (Input × Array ℕ) × ℕ => z.2)
    (m := fun z => z.2) (.snd .arg) (.snd .arg)
    (getSurvivor.focus src) (getPickup.focus (.snd (.fst .arg)))
  exact Plan.output code (.split (.comp .fst .fst) .arg)

def planLabels : Plan F (fun x => keep x (labels x)) :=
  saveJoin (p := order) (q := flagLabels) planOrder planFlagLabels

end

section

variable {F : Type} [Field F] [DecidableEq F]

def getMarked : FlagCode F isMarked := by
  unfold FlagCode isMarked
  apply bindExpr
  · exact .read .index (.fst .arg) (.snd .arg) (.lit .index 0)
  exact .idx .eq (.snd .arg) (.lit .index 1)

def getActive : FlagCode F activeSlot := by
  unfold FlagCode activeSlot
  apply bindExpr
  · exact .idx .div (.snd .arg) (.lit .index 4)
  exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) getMarked

def planVertices :
    Plan F (fun z : Input × Array ℕ => keep z (vertices z.1 z.2)) := by
  unfold vertices
  apply saveBind
  · exact .size (.snd (.fst .arg))
  have code := planMark (F := F) (n := fun z : (Input × Array ℕ) × ℕ => z.1.1.1)
    (m := fun z => z.2) (.fst (.fst (.fst .arg))) (.snd .arg)
    (getActive.focus (.snd (.fst .arg))) (getPickup.focus (.snd (.fst (.fst .arg))))
  exact Plan.output code (.split .fst .arg)

def planTogether {X Y Z : Type} {p : X → Run Y} {q : X → Y → Run Z}
    (hp : Plan F (fun x => keep x (p x)))
    (hq : Plan F (fun z : X × Y => keep z (q z.1 z.2))) :
    Plan F (fun x => keep x (together p q x)) :=
  .pipe hp (.output hq .assoc)

def planFlags : Plan F (fun x => keep x (flags x)) :=
  planTogether (p := labels) (q := vertices) planLabels planVertices

end

end GMP.Flat
