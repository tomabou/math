import GMP.Strict.Reader

/-! # The revised first pass, with exact costs before guard insertion -/

namespace GMP.Execution.Strict

open GMP.Screen Constants

def beginWork : P Screen.Context Screen.State :=
  Screen.start (.fst (.fst .arg)) (.snd .arg)

theorem begins (x : Screen.Context) : (beginWork.eval x).1.1 = x :=
  congrArg (fun z => z.1.1)
    (Screen.start_run (.fst (.fst .arg)) (.snd .arg) x)

def assembly (t : T GMP.Input ℕ) (p : P (ℕ × Screen.State) Screen.State) : P GMP.Input Answer :=
  .bind t <|
  .output (.pipe beginWork (.loop (.snd (.fst .arg)) p)) (.split .fst .snd)

def firstScan (r : Rest) := assembly countPairs (dispatch reader r)

theorem clean_scan (r : Rest) (clean_r : literals r = []) : literals (firstScan r) = [] := by
  have same : literals (firstScan r) = literals r ++ [] := by with_unfolding_all rfl
  rw [same,clean_r]
  rfl

variable {r : Rest}

theorem step_same {p : P (ℕ × Screen.State) Screen.State} (old : p = dispatch Screen.labels r)
    (i : ℕ) (x : Screen.State) :
    ((dispatch reader r).eval (i,x)).1 = (p.eval (i,x)).1 ∧
    ((dispatch reader r).eval (i,x)).2.length = (p.eval (i,x)).2.length + 6 := by
  subst p
  exact step_price r i x

private theorem prior (i : ℕ) (x : Screen.State) :
    (Screen.run Screen.step (i,x)).1.1 = x.1 :=
  congrArg (fun z => z.1.1) (Screen.step_run i x)

private theorem preserve {p : P (ℕ × Screen.State) Screen.State} (old : p = dispatch Screen.labels r)
    (h : ∀ i x, (Screen.run p (i,x)).1.1 = x.1)
    (i : ℕ) (x : Screen.State) : ((dispatch reader r).eval (i,x)).1.1 = x.1 :=
  (congrArg Prod.fst (step_same old i x).1).trans (h i x)

theorem unchanged (old : Screen.step = dispatch Screen.labels r) :
    ∀ i x, ((dispatch reader r).eval (i,x)).1.1 = x.1 :=
  preserve (p := Screen.step) old prior

private theorem extra {p : P (ℕ × Screen.State) Screen.State} (old : p = dispatch Screen.labels r)
    (k i : ℕ) (x : Screen.State) :
    let a := repeatFrom (dispatch reader r).eval k i x
    let b := repeatFrom p.eval k i x
    a.1 = b.1 ∧ a.2.length = b.2.length + 6*k := by
  induction k generalizing i x with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨equal,price⟩ := step_same old i x
    obtain ⟨same,bill⟩ := ih (i+1) (p.eval (i,x)).1
    simp only [repeatFrom,equal,price,same,bill,List.length_cons,List.length_append]
    exact ⟨trivial,by omega⟩

theorem scan_price (old : Screen.step = dispatch Screen.labels r)
    (x : GMP.Input) :
    ((firstScan r).eval x).1 = (Screen.scan.eval x).1 ∧
    ((firstScan r).eval x).2.length =
      (Screen.scan.eval x).2.length + 4 + 6*(x.2.size/4) := by
  have prior : Screen.scan = assembly Screen.pairs Screen.step := rfl
  have count : (Screen.pairs.eval x).1 = x.2.size/4 := rfl
  obtain ⟨same,price⟩ := pair_count x
  obtain ⟨e,p⟩ := extra old (x.2.size/4) 0 (beginWork.eval (x,x.2.size/4)).1
  simp only [firstScan,prior,assembly,Code.eval,post,join,same,price,count,
    ReadView.run,begins,List.length_append,List.length_cons,e,p]
  exact ⟨trivial,by omega⟩

abbrev Tail := P Answer (Array Bool)

/-- Only the grouping of calls changes. Their order, including
the two bindings between the three calls, is preserved. -/
theorem split (p : GraphicCode) : ∃ f : Tail,
    ∀ x, (Screen.compile p).eval x = (Code.pipe Screen.scan f).eval x := by
  have quoted : ∃ k : P (Answer × Bool) (Array Bool),
      Screen.compile p = .pipe Screen.front k := ⟨_,rfl⟩
  obtain ⟨k,eq⟩ := quoted
  exact ⟨.pipe Screen.check k,fun x => by
    simp only [eq,Screen.front,Code.eval,join,List.append_assoc,List.cons_append]⟩

/-- Assemble the normalized scan and the usual constant-pool compiler
for all remaining instructions, including the final cardinality test. -/
def source (r : Rest) (t : Tail) : GraphicCode := .pipe (firstScan r) t

theorem normalized (p : GraphicCode) :
    ∃ (r : Rest) (f : Tail) (A : ℕ),
      Screen.step = dispatch Screen.labels r ∧
      literals (source r f) = [] ∧
      ∀ x, ((source r f).eval x).1 = ((Screen.compile p).eval x).1 ∧
        ((source r f).eval x).2.length =
          ((Screen.compile p).eval x).2.length + A + 4 + 6*(x.2.size/4) := by
  obtain ⟨r,old,c⟩ := apart
  obtain ⟨tail,eq⟩ := split p
  obtain ⟨f,cf,correct⟩ := eliminate tail
  refine ⟨r,f,(initial (literals tail)).length,old,?_,?_⟩
  · simp [source,literals,clean_scan r c,cf]
  intro x
  obtain ⟨same,price⟩ := scan_price old x
  simp only [eq,source,Code.eval,join,same,correct,price,List.length_append,List.length_cons]
  exact ⟨trivial,by omega⟩

end GMP.Execution.Strict
