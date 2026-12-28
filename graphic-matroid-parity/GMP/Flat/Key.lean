import GMP.Flat.Count

/-! # Computing the normalized endpoints and sorting digit -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {F : Type} [Field F] [DecidableEq F]

def edgeFormat : Format F false Edge := .pair .index .index
def pairFormat : Format F false Pair := .pair edgeFormat edgeFormat

def getEdgeAt : Formula F (fun z : Array ℕ × ℕ => edgeAt z.1 z.2) := by
  unfold edgeAt
  apply bindExpr
  · exact .read .index (.fst .arg) (.snd .arg) (.lit .index 0)
  apply bindExpr
  · exact .idx .add (.snd (.fst .arg)) (.lit .index 1)
  apply bindExpr
  · exact .read .index (.fst (.fst (.fst .arg))) (.snd .arg) (.lit .index 0)
  exact .value edgeFormat (.pair (.snd (.fst (.fst .arg))) (.snd .arg))

def getPair : Formula F (fun z : Array ℕ × ℕ => readPair z.1 z.2) := by
  unfold readPair
  apply bindExpr
  · exact .idx .mul (.lit .index 4) (.snd .arg)
  apply bindExpr
  · exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) getEdgeAt
  apply bindExpr
  · exact .idx .add (.snd (.fst .arg)) (.lit .index 2)
  apply bindExpr
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd .arg)) getEdgeAt
  exact .value pairFormat (.pair (.snd (.fst (.fst .arg))) (.snd .arg))

def getOriented : Formula F oriented :=
  .branch (.idx .le (.fst .arg) (.snd .arg)) (.value edgeFormat .arg)
    (.value edgeFormat (.pair (.snd .arg) (.fst .arg)))

def getInOrder : Formula F (fun z : Pair => inOrder z.1 z.2) :=
  .branch (.idx .eq (.fst (.fst .arg)) (.fst (.snd .arg)))
    (.idx .le (.snd (.fst .arg)) (.snd (.snd .arg)))
    (.idx .lt (.fst (.fst .arg)) (.fst (.snd .arg)))

def getOrdered : Formula F ordered := by
  unfold ordered
  apply bindExpr
  · exact .input (.fst .arg) getOriented
  apply bindExpr
  · exact .input (.snd (.fst .arg)) getOriented
  exact .branch (.input (.pair (.snd (.fst .arg)) (.snd .arg)) getInOrder)
    (.value pairFormat (.pair (.snd (.fst .arg)) (.snd .arg)))
    (.value pairFormat (.pair (.snd .arg) (.snd (.fst .arg))))

def getKey : Formula F (fun z : Array ℕ × ℕ => readKey z.1 z.2) :=
  bindExpr (q := fun _ => ordered) getPair (.input (.snd .arg) getOrdered)

def getDigit {proj : Pair → ℕ} (h : Borrow F proj) : DigitCode F (digit proj) :=
  bindExpr (q := fun _ t => ret (proj t)) getKey (.value .index (.comp (.snd .arg) h))

end

section

variable {E F : Type} [Field F] [DecidableEq F] {f : E → Digit} {n : E → ℕ}

def planTabStep (hf : DigitCode F f) :
    Plan F (fun z : ℕ × E × Array ℕ => keep z.2.1 (tabStep (f z.2.1) z.1 z.2.2)) := by
  unfold tabStep
  apply saveBind
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  exact saveEdit (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

def planTabulate (hf : DigitCode F f) (hn : Borrow F n) :
    Plan F (fun x => keep x (tabulate (n x) (f x))) := by
  have run := planLoop (body := fun i e => tabStep (f e) i) hn (planTabStep hf)
  exact Plan.pipe (Plan.extend .index hn (.lit .index 0)) run

end

end GMP.Flat
