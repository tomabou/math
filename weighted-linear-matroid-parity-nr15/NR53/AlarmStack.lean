import NR53.AlarmAction

/-! The stack frame consists of the physical client data, the two banks and a scalar deadline. Its induction index and correctness certificates stay outside the code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {u : X → Plan} {R : I → Addr → Bool}

abbrev Frame (A : Type*) := A × Banks × ℤ
def physical (x : I → X) (j : Frame I) : Frame X := (x j.1,j.2)
def endAt (j : Frame I) : Result := (j.2.2,j.2.1,nil)
def checkAt (x : I → X) (u : X → Plan) (j : Frame I) :=
  test j.2.2 (winning (u (x j.1)) j.2.1)
def keyAt (x : I → X) (u : X → Plan) (j : Frame I) :=
  point (u (x j.1)) j.2.1
def mergeAt (x : I → X) (u : X → Plan) (j : Frame I × Result) :=
  report (winning (u (x j.1.1)) j.1.2.1).2.1 (keyAt x u j.1) j.2
def nextAt (x : I → X) (u : X → Plan) (R : I → Addr → Bool) (j : Frame I) : Frame X :=
  (x j.1,discard (u (x j.1)) j.2.1 (keyAt x u j),
    limit (u (x j.1)) j.2.1 j.2.2 (R j.1))

abbrev Interior (x : I → X) (u : X → Plan) :=
  {j : Frame I // inside (u (x j.1)) (keyAt x u j)}
abbrev Request (x : I → X) (u : X → Plan) :=
  Σ i : I, {e : Addr // inside (u (x i)) e}
def Reader (F : Type) [Field F] [DecidableEq F] (x : I → X) (u : X → Plan)
    (R : I → Addr → Bool) (T : I → ℝ) :=
  Paid F (fun j : Request x u => (x j.1,j.2.val)) (fun j => R j.1 j.2) (fun j => T j.1)

theorem end_paid (b : Budget T) :
    Paid F (physical x) endAt (fun j => T j.1) := by
  have p := Fixed.var (X:=Frame X) (F:=F)
  exact (p.snd.snd.pair (p.snd.fst.pair fixed_nil)).paid _ (fun j => b j.1)

attribute [local irreducible] winning test report point

theorem checkAt_paid (l : Fixed F u) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F (physical x) (checkAt x u) (fun j => T j.1) := by
  have p := Fixed.var (X:=Frame X) (F:=F)
  unfold checkAt physical
  exact check_paid (p.fst.seq l) p.snd.fst p.snd.snd (fun j => w j.1)

theorem mergeAt_paid (l : Fixed F u) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F (fun j : Frame I × Result => (physical x j.1,j.2))
      (mergeAt x u) (fun j => T j.1.1) := by
  have p := Fixed.var (X:=Frame X × Result) (F:=F)
  unfold mergeAt keyAt physical
  exact merge_paid (p.fst.fst.seq l) p.fst.snd.fst p.snd (fun j => w j.1.1)

end NR53.Alarm
