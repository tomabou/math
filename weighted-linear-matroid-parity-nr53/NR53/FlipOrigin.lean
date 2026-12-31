import NR53.FlipFixed
import NR53.FrontTrace

/-! The initial physical board just references the original rectangular array. Only its side indicators need filling. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flip
open Finset Matrix Module Skew Wedge Wedge.Spin Elim
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {side : Fin n → Bool} {X : List (Fin n)}
  {i j : Fin n}
variable {I : Type*} {T : I → ℝ} {s : ℝ}

def origin (x : Front.Data F) : Board F :=
  (x.1.1,tab false x.1.1 (fun i => decide (i < x.1.2)),x.2.2.1)

def first (n m : ℕ) := Hubs.side (Front.small n m)

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Front.Data F}
theorem init (a : Front.InputOK R x) : Encodes (origin x) D.B (first n x.1.2) := by
  refine ⟨a.length,?_,?_,D.form,a.color⟩
  · intro i
    simp only [origin,a.length,tab_in _ _ i.isLt,first,Hubs.side,Front.small_mem]
  · intro i j h
    have t : i.val < x.1.2 := by simpa [first,Hubs.side] using h
    simpa [Front.edge,t,origin] using a.mat i j

theorem first_count {m : ℕ} (u : m ≤ n) :
    Fintype.card {i // first n m i = true} = m := by
  rw [Fintype.card_subtype,← Front.small_card u]
  congr 1
  ext i
  simp [first,Hubs.side,Front.small_card u]

theorem paid_origin (x : I → Front.Data F) (b : Budget T)
    (l : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => origin (x i)) T := by
  have z := Fixed.var (F:=F) (X:=Front.Data F)
  have w := Fixed.var (F:=F) (X:=Front.Data F × ℕ)
  have k := Fixed.payTab z.fst.fst (.bit false) (w.snd.lt w.fst.fst.snd) x b l
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  exact a.fst.fst.pair (k.pair a.snd.snd.fst)

end NR53.Flip
