import NR53.HeldRay

/-! Transfer any two stored directions to their two physical axes. In particular one can peel off a pair that still refers to a third pivot. Read both values before either assignment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {z : Board F} {b o : Bool} {a d : Ray F} {L R : Basis F}

def dst (z : Board F) (b : Bool) (i j : ℕ) (v : F) :=
  assign z (axis b i j) (axis b j i) v

def exchange (z : Board F) (b : Bool) (r t : ℕ) (a d : Ray F) (j : ℕ) :=
  let x := probe (line z b) a (site j)
  let y := probe (line z b) d (site j)
  dst (dst z b r j x) b t j y

def rewritePair (z : Board F) (b : Bool) (r t : ℕ) (a d : Ray F) (k : ℕ) :=
  scan z (fun j v => exchange v b r t a d j) k

@[simp] theorem same_lists :
    (rewritePair z b r t a d k).2 = z.2 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem line_dst {v : F} :
    line (dst z b r k v) b i j = if i = r ∧ j = k then v else line z b i j := by
  cases b <;> simp [line,dst,axis,read_assign,and_comm]

theorem line_exchange (e : r ≠ t) :
    line (exchange z b r t a d k) b i j =
      if j = k then
        if i = r then probe (line z b) a (site k)
        else if i = t then probe (line z b) d (site k) else line z b i j
      else line z b i j := by
  unfold exchange
  rw [line_dst,line_dst]
  by_cases x : i = r
  · subst i;simp [e]
  · by_cases y : i = t <;> by_cases u : j = k <;> simp [x,y,u]
    grind

theorem probe_at (u : ∀ i, A i j = B i j) :
    probe A a (site j) = probe B a (site j) := by
  simp only [probe,site,u]

theorem line_rewrite (e : r ≠ t) :
    line (rewritePair z b r t a d k) b i j =
      if j < k then
        if i = r then probe (line z b) a (site j)
        else if i = t then probe (line z b) d (site j) else line z b i j
      else line z b i j := by
  induction k generalizing i j with
  | zero => simp [rewritePair,scan]
  | succ k ih =>
    change line (exchange (rewritePair z b r t a d k) b r t a d k) b i j = _
    rw [line_exchange e,ih]
    by_cases q : j = k
    · subst j
      have g (i) : line (rewritePair z b r t a d k) b i k = line z b i k := by
        rw [ih,ite_eq_right (lt_irrefl _)]
      simp [probe_at g]
    · simp only [ite_eq_right q,show j < k+1 ↔ j < k by omega]

end NR53.Held
