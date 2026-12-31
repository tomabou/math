import NR53.IndexStack
import NR53.StackTime

/-! Computing the active pointer array and writing at the next unoccupied cell each require one bounded pass over the axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover Front Phys
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p : ℕ} {x y : Cabinet F}
  {M : Finset (Fin n)} {s π : Fin n → ℤ} {i j : Fin n} {h : ℕ} {X : Set (Fin n)}
  {A : Tagged F (Fin n) (Fin p)}
  {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n} {k : H}
  {Q : H → Tagged F (Fin n) (Fin p)} {α : Fin n → Fin p → Prop}
  {I : Type*} {T : I → ℝ}
namespace IndexStack
variable {d : IndexStack F}

abbrev State (F : Type) := Cabinet F × IndexStack F

theorem paid_active (z : I → State F) (b : Budget T)
    (l : ∀ i, ((z i).1.1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F z (fun i => active (z i).2 (z i).1) T := by
  have a := Fixed.var (F:=F) (X:=State F)
  have y := Fixed.var (F:=F) (X:=State F × ℕ)
  have v := (y.fst.snd.snd.fst.get y.snd).get (y.fst.fst.snd.get y.snd).snd.fst
  have t := a.fst.fst.fst.fst.fst.fst.fst.payTab (Bind.fix_single Bind.fix_ptr) v z b l
  have p := Paid.input (F:=F) (a:=z) (T:=T)
  exact p.snd.fst.pair (t.pair p.snd.snd.snd)

/-! Bill the stack operation and its live-page update together, including the computation of the stopping horizon and the formation survey. -/
def step (z : State F) : State F :=
  (tick z.1,if leftTime z.1 = 0 then z.2 else record z.2 z.1)

def run (z : State F) : State F := step^[checks z.1] z

end IndexStack

end NR53.Packing
