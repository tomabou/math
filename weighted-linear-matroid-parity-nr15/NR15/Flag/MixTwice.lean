import NR15.Flag.MixRun
/-! Uniform cost and correctness of the two-sided replay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open Lace

variable {τ : ι → Ticket F}
    (pos : 0 < δ)
    (f : ∀ i, publicCost δ (τ i) (T i))

include pos f in
theorem twice_paid : Paid F τ (twice ∘ τ) T := by
  have h : Budget T := fun i => (f i).1.budget
  have p := (Fixed.var (X:=Ticket F) (F:=F)).paid τ h
  have a : Paid F τ (first ∘ τ) T :=
    ((show Fixed F (forward (F:=F)) by circuit).paid _ h).seq
      (move_paid (z:=forward ∘ τ) pos (fun i => (f i).1))
  have k := p.fst.snd.fst
  have v := p.fst.snd.snd
  have w := p.fst.fst.snd.snd
  have b : Paid F τ (rear ∘ τ) T :=
    ((p.fst.fst.fst.pair w).pair v).pair (((w.pair k).pair (a.pair p.snd)).seq
      (paid_transcribe h (fun i => (f i).2.2)))
  have c := b.seq (move_paid (z:=rear ∘ τ) pos (fun i => (f i).2.1))
  have l : bill T (fun i => (τ i).1.1.2.2) (fun i => (τ i).1.2.2) :=
    fun i c => ((f i).2.1 c).2
  exact ((v.pair w).pair (c.pair a)).seq (paid_transcribe h l.swap)

def legal (B : Form F N) (P Q R : Reg F N) (x : Trial F) :=
  Covers B P Q x.2 → correct B P R (plates x)

theorem legal.apply {x : Trial F} (h : legal B P Q R x)
    (p : Indexed x.1.1.2 P) (q : Indexed x.1.2 R) (u : Covers B P Q x.2) :
    Covers B P R (move x) := (h u).copy p q

theorem twice_valid {x : Ticket F} {U : Reg F N}
    (old : Covers B P P x.2)
    (a : Indexed x.1.1.2.1 P) (b : Indexed x.1.1.2.2 P')
    (q : Indexed x.1.2.1 Q) (r : Indexed x.1.2.2 R)
    (scope : Q ≤ P) (intact : U ≤ P) (finish : P' ≤ U ⊔ R)
    (off : Away U x.1.2.2)
    (left : legal B P Q R (forward x))
    (right : legal B.flip P' Q R (rear x)) :
    Covers B P' P' (twice x) := by
  exact two_sided (G:=x.2) (H:=x.2) (J:=(rear x).2)
    (m:=plates (forward x)) (m':=plates (rear x))
    (left (old.cut le_rfl scope)) a q r b (old.cut le_rfl intact) off
    intact scope finish right

end NR15.Flag.Aux.Mix
