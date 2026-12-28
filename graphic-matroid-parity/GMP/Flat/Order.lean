import GMP.Flat.Key

/-! # Stable counting sort on the four endpoints -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {E F : Type} [Field F] [DecidableEq F] {d : E → Digit} {src : E → Array ℕ}
    {n : E → ℕ}

def planPlace (hd : DigitCode F d) (hs : Borrow F src) :
    Plan F (fun z : ℕ × E × Cells =>
      keep z.2.1 (place (d z.2.1) (src z.2.1) z.1 z.2.2)) := by
  unfold place
  apply saveBind
  · exact .read .index (.comp (.fst (.snd .arg)) hs) (.fst .arg) (.lit .index 0)
  apply saveBind
  · exact .input (.pair (.fst (.snd (.fst .arg))) (.snd .arg)) hd
  apply saveBind
  · exact .read .index (.fst (.snd (.snd (.fst (.fst .arg))))) (.snd .arg) (.lit .index 0)
  apply saveBind
  · exact .idx .add (.snd .arg) (.lit .index 1)
  apply writeBoth
  · exact .comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))
  · exact .snd (.fst (.fst .arg))
  · exact .snd .arg
  · exact .snd (.fst .arg)
  · exact .snd (.fst (.fst (.fst .arg)))

private def scatterRecipe
    (f : Digit → Array ℕ → ℕ → Cells → Run Cells)
    (checked : ∀ {E' : Type} {d' : E' → Digit} {src' : E' → Array ℕ},
      DigitCode F d' → Borrow F src' →
      Plan F (fun z : ℕ × E' × Cells =>
        keep z.2.1 (f (d' z.2.1) (src' z.2.1) z.1 z.2.2)))
    (hd : DigitCode F d) (hs : Borrow F src) :
    Plan F (fun z : E × Array ℕ => keep z.1
      (Cost.bind (size (src z.1)) fun m =>
       Cost.bind (alloc m 0) fun out =>
       Cost.bind (loop m (f (d z.1) (src z.1)) (z.2,out)) fun result =>
       ret result.2)) := by
  have hd' : DigitCode F (fun p : E × ℕ => d p.1) := hd.focus (.fst .arg)
  have hs' : Borrow F (fun p : E × ℕ => src p.1) := .comp (.fst .arg) hs
  have step := planDynamic (body := fun e => f (d e) (src e)) (checked hd' hs')
  have finish := Plan.pipe step (.value (.split .arg .snd))
  have rearrange : Wire F (fun z : ((E × Array ℕ) × ℕ) × Array ℕ =>
      ((z.1.1.1,z.1.1.2,z.2),z.1.2)) :=
    .comp rotateLast (.split .assoc .arg)
  have allocStep := Plan.pipe
    (Plan.extend (n := fun z : (E × Array ℕ) × ℕ => z.2) .index (.snd .arg) (.lit .index 0))
    (Plan.input rearrange finish)
  exact saveBind (e := fun z => z.1) (p := fun z : E × Array ℕ => size (src z.1))
    (q := fun z m => Cost.bind (alloc m 0) fun out =>
       Cost.bind (loop m (f (d z.1) (src z.1)) (z.2,out)) fun result => ret result.2)
    (Formula.size (.comp (.fst .arg) hs)) allocStep

private theorem scatter_def (d : Digit) (src dst : Array ℕ) :
    scatter d src dst = Cost.bind (size src) fun m =>
      Cost.bind (alloc m 0) fun out =>
      Cost.bind (loop m (place d src) (dst,out)) fun result => ret result.2 := rfl

def planScatter (hd : DigitCode F d) (hs : Borrow F src) :
    Plan F (fun z : E × Array ℕ => keep z.1 (scatter (d z.1) (src z.1) z.2)) := by
  simp only [scatter_def]
  exact scatterRecipe place (fun {_ _ _} => planPlace) hd hs

def planPass (hd : DigitCode F d) (hs : Borrow F src) (hn : Borrow F n) :
    Plan F (fun x => keep x (pass (d x) (src x) (n x))) := by
  exact saveJoin (p := fun x => histogram (d x) (src x) (n x))
    (q := fun x t => Cost.bind (prefixScan (n x) t) (scatter (d x) (src x)))
    (planHistogram hd hs hn) (Plan.pipe (planPrefix hn) (planScatter hd hs))

end

section

variable {F E T : Type} [Field F] [DecidableEq F]

def getNumPairs : Formula F numPairs :=
  bindExpr (q := fun _ top => Cost.div top 4) (.size .arg)
    (.idx .div (.snd .arg) (.lit .index 4))

def planIdentity {a : E → Array ℕ} (h : Borrow F a) :
    Plan F (fun x => keep x (identityArray (a x))) := by
  unfold identityArray
  apply saveBind
  · exact .input h getNumPairs
  have hd : DigitCode F (fun _ : E × ℕ => ret) := Formula.value .index (.snd .arg)
  have out := planTabulate hd (.snd .arg)
  exact Plan.output out (.split .fst .arg)

def planReorder {f : Pair → ℕ} (h : Borrow F f) :
    Plan F (fun z : Input × Array ℕ => keep z.1 (reorder f z.1 z.2)) := by
  have hd : DigitCode F (fun z : Input × Array ℕ => digit f z.1.2) :=
    (getDigit h).focus (.snd (.fst .arg))
  have work := planPass hd (.snd .arg) (.fst (.fst .arg))
  exact Plan.output work (.split .fst .arg)

def planFour {start : E → Run T} {p q r s : E → T → Run T}
    (h : Plan F (fun x => keep x (start x)))
    (a : Plan F (fun z : E × T => keep z.1 (p z.1 z.2)))
    (b : Plan F (fun z : E × T => keep z.1 (q z.1 z.2)))
    (c : Plan F (fun z : E × T => keep z.1 (r z.1 z.2)))
    (d : Plan F (fun z : E × T => keep z.1 (s z.1 z.2))) :
    Plan F (fun x => keep x (four start p q r s x)) :=
  .pipe h (.pipe a (.pipe b (.pipe c d)))

def planOrder : Plan F (fun x => keep x (order x)) :=
  planFour (start := fun x : Input => identityArray x.2)
    (p := reorder (·.2.2)) (q := reorder (·.2.1))
    (r := reorder (·.1.2)) (s := reorder (·.1.1))
    (planIdentity (.snd .arg)) (planReorder (.snd (.snd .arg)))
    (planReorder (.fst (.snd .arg))) (planReorder (.snd (.fst .arg)))
    (planReorder (.fst (.fst .arg)))

end

end GMP.Flat
