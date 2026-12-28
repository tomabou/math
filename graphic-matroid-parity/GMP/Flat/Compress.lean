import GMP.Flat.Labels

/-! # Numbering and copying the retained graph -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {E F : Type} [Field F] [DecidableEq F]

def planAdd :
    Plan F (fun z : ℕ × E × Numbers => keep z.2.1 (addID z.1 z.2.2)) := by
  unfold addID
  apply saveBind
  · exact .idx .add (.fst (.snd (.snd .arg))) (.lit .index 1)
  have m : Wire F (fun w : (ℕ × E × Numbers) × ℕ => ((w.1.2.1,w.2),w.1.2.2.2)) :=
    .comp (.split (.comp .snd (.split .arg .snd)) .arg) rotateLast
  have c : Borrow F (fun w : (ℕ × E × Numbers) × ℕ => w.1.2.2.1) :=
    .fst (.snd (.snd (.fst .arg)))
  have i : Borrow F (fun w : (ℕ × E × Numbers) × ℕ => w.1.1) := .fst (.fst .arg)
  exact Plan.output (writeBoth m c i i c) .assoc

def planAssign {mask : E → Array ℕ} (h : Borrow F mask) :
    Plan F (fun z : ℕ × E × Numbers =>
      keep z.2.1 (assign (mask z.2.1) z.1 z.2.2)) := by
  unfold assign
  apply saveBranch
  · exact .input (.pair (.comp (.fst (.snd .arg)) h) (.fst .arg)) getMarked
  · exact planAdd
  · exact .value .snd

def planNumber {mask : E → Array ℕ} (h : Borrow F mask) :
    Plan F (fun z => keep z (number (mask z))) := by
  unfold number
  apply saveBind
  · exact .size h
  have m : Wire F (fun z : ((E × ℕ) × Array ℕ) × Array ℕ =>
      (z.1.1, (0,z.1.2,z.2))) :=
    .comp .assoc (.split .arg (.comp (.save .index (.lit .index 0)) .swap))
  have work := planLoop (n := fun z : E × ℕ => z.2)
    (body := fun i (z : E × ℕ) => assign (mask z.1) i) (.snd .arg)
    (planAssign (.comp (.fst .arg) h))
  have two := Plan.extend (F := F) (n := fun z : (E × ℕ) × Array ℕ => z.1.2)
    .index (.snd (.fst .arg)) (.lit .index 0)
  have one := Plan.extend (F := F) (n := fun z : E × ℕ => z.2)
    .index (.snd .arg) (.lit .index 0)
  exact Plan.pipe one (Plan.pipe two
    (.input m (.output work (.split .fst .arg))))

def planNumbered : Plan F numbered := by
  have code := planTogether (F := F) (p := fun a : Cells => number a.1)
    (q := fun a _ => number a.2) (planNumber (.fst .arg))
    (planNumber (.snd (.fst .arg)))
  exact Plan.output code .snd

def savePipe {X Y : Type} {p : E → Run X} {q : X → Run Y}
    (hp : Plan F (fun x => keep x (p x))) (hq : Plan F q) :
    Plan F (fun x => keep x (Cost.bind (p x) q)) :=
  Plan.pipe hp (.frame hq)

def planLayout : Plan F (fun x => keep x (layout x)) :=
  savePipe (p := flags) (q := numbered) planFlags planNumbered

end

section

variable {F E X Y : Type} [Field F] [DecidableEq F]

def getRename :
    DigitCode F (fun z : Array ℕ × Cells => renameVertex z.1 z.2.1 z.2.2) := by
  unfold DigitCode renameVertex
  apply bindExpr
  · exact .idx .div (.snd .arg) (.lit .index 4)
  apply bindExpr
  · exact .read .index (.fst (.snd (.fst (.fst .arg)))) (.snd .arg) (.lit .index 0)
  apply bindExpr
  · exact .idx .mul (.lit .index 4) (.snd .arg)
  apply bindExpr
  · exact .idx .mod (.snd (.fst (.fst (.fst .arg)))) (.lit .index 4)
  apply bindExpr
  · exact .idx .add (.snd (.fst .arg)) (.snd .arg)
  apply bindExpr
  · exact .read .index (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))
      (.snd .arg) (.lit .index 0)
  exact .read .index (.snd (.snd (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))))
    (.snd .arg) (.lit .index 0)

def planGraph :
    Plan F (fun z : Input × Tables => writeGraph z.1 z.2) := by
  unfold writeGraph
  apply bindPlan
  · exact .idx .mul (.lit .index 4) (.fst (.fst (.snd .arg)))
  have src : Borrow F (fun z : (Input × Tables) × ℕ =>
      (z.1.1.2,z.1.2.1.2.1,z.1.2.2.2.2)) :=
    .pair (.snd (.fst (.fst .arg))) (.pair
      (.fst (.snd (.fst (.snd (.fst .arg))))) (.snd (.snd (.snd (.snd (.fst .arg))))))
  have t := planTabulate (n := fun z : (Input × Tables) × ℕ => z.2)
    (getRename.focus src) (.snd .arg)
  have out : Wire F (fun z : ((Input × Tables) × ℕ) × Array ℕ =>
      (z.1.1.2.1.2.1,z.1.1.2.2.1,z.2)) :=
    .comp (.split (.comp (.comp .fst .snd)
      (.split (.comp .snd .fst) .fst)) .arg) .assoc
  exact Plan.pipe t (.value out)

def supply {p : E → Run X} {q : E → X → Run Y}
    (hp : Plan F (fun x => keep x (p x)))
    (hq : Plan F (fun z : E × X => q z.1 z.2)) :
    Plan F (fun x => Cost.bind (p x) (q x)) :=
  Plan.pipe hp hq

def planCompress : Plan F compress :=
  supply (p := layout) (q := writeGraph) planLayout planGraph

end

end GMP.Flat
