import GMP.Flat.Compress

/-! # Lifting a Boolean mask back to all original pair labels -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {F : Type} [Field F] [DecidableEq F]

def planLift : Plan F liftMask := by
  unfold liftMask
  apply bindPlan
  · exact .size (.fst .arg)
  apply bindPlan
  · exact .size (.snd (.fst .arg))
  have code := planMark (F := F) (n := fun z : (Cells × ℕ) × ℕ => z.1.2)
    (m := fun z => z.2) (.snd (.fst .arg)) (.snd .arg)
    (getMarked.focus (.snd (.fst (.fst .arg))))
    (getPickup.focus (.fst (.fst (.fst .arg))))
  exact Plan.output code .snd

def planNoSlots : Formula F noSlots := by
  unfold noSlots
  apply bindExpr
  · exact .size (.snd (.snd .arg))
  exact .idx .eq (.snd .arg) (.lit .index 0)

def planEmpty : Plan F emptyMask := by
  unfold emptyMask
  apply bindPlan
  · exact .size (.fst .arg)
  exact .alloc .index (.snd .arg) (.lit .index 0)

def planFinish {p : Reduction.ArrayCode.Solver} (h : Plan F p) :
    Plan F (finish p) :=
  .branch planNoSlots planEmpty (.pipe (.frame h) planLift)

def planWrap {p : Reduction.ArrayCode.Solver} (h : Plan F p) : Plan F (wrap p) :=
  .pipe planCompress (planFinish h)

end

section

variable {F E : Type} [Field F] [DecidableEq F]

def planBooleanStep {f : E → Flag} (hf : FlagCode F f) :
    Plan F (fun z : ℕ × E × Array Bool =>
      keep z.2.1 (booleanStep (f z.2.1) z.1 z.2.2)) := by
  unfold booleanStep
  apply saveBind
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  exact .update .bit (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

def planBooleanTable {n : E → ℕ} {f : E → Flag}
    (hn : Borrow F n) (hf : FlagCode F f) :
    Plan F (fun e => keep e (booleanTable (n e) (f e))) := by
  have run := planLoop (body := fun i e => booleanStep (f e) i) hn
    (planBooleanStep hf)
  exact Plan.pipe (Plan.extend .bit hn (.lit .bit false)) run

def planExport : Plan F exportBits := by
  unfold exportBits
  apply bindPlan
  · exact .size .arg
  have code := planBooleanTable (F := F) (n := fun z : Array ℕ × ℕ => z.2)
    (.snd .arg) (getMarked.focus (.fst .arg))
  exact .output code .snd

def getToIndex : DigitCode F toIndex :=
  Formula.branch (.read .bit (.fst .arg) (.snd .arg) (.lit .bit false))
    (.value .index (.lit .index 1)) (.value .index (.lit .index 0))

def planImport : Plan F importBits := by
  unfold importBits
  apply bindPlan
  · exact .size .arg
  have code := planTabulate (F := F) (n := fun z : Array Bool × ℕ => z.2)
    (getToIndex.focus (.fst .arg)) (.snd .arg)
  exact .output code .snd

end

end GMP.Flat
