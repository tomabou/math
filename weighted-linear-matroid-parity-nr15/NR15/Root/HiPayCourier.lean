import NR15.Root.HiCourier
import NR15.Root.HiPayRain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Courier
open NR53.Branched NR53.Phys NR53.Front NR53.Skew NR53.Repair
open NR15.Flag.Aux NR15.Root.High.Logbook Matrix
variable {F : Type} [Field F] [DecidableEq F] {n d : ℕ} {i j : Fin n}
  {C G D : Matrix (Fin n) (Fin n) F} {x y : Fin n → F}
  {c : Mem F} {S : Set (Fin n)} {π : Table F} {Z : ℕ → Fin n → F}

open NR15.Flag

abbrev Cargo (F : Type) := ℕ × ℕ × Mix F × Mem F × Aux.Table F
def bear (z : Cargo F) := amend z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def Charge (z : Cargo F) (a : ℝ) :=
  let π := z.2.2.2.2
  (1:ℝ) ≤ a ∧ (Aux.height π:ℝ) ≤ a ∧ (z.1:ℝ) ≤ a ∧
  (Aux.height π:ℝ) * (z.1:ℝ) ≤ a ∧
  (z.2.1:ℝ) ≤ a ∧ (Aux.width π:ℝ) ≤ a ∧
  (z.2.1:ℝ) * (Aux.width π:ℝ) ≤ a

theorem pay_amend {I : Type*} {x : I → Cargo F} {T : I → ℝ} (h : ∀ i, Charge (x i) (T i)) :
    Paid F x (fun i => bear (x i)) T := by
  have b : Budget T := fun i => (h i).1
  have r : Fixed F (fun z : (Cargo F × ℕ) × ℕ =>
      line z.1.1.2.2.1 z.1.1.2.2.2.1 (z.1.1.2.2.2.2.2.1 z.1.2) z.2) := by unfold line; circuit
  have s : Fixed F (fun z : (Cargo F × ℕ) × ℕ =>
      line z.1.1.2.2.1 z.1.1.2.2.2.1 (fun i => z.1.1.2.2.2.2.2.2.1 i z.2) z.1.2) := by
    unfold line; circuit
  have e := Fixed.var (F:=F) (X:=Cargo F)
  have l := e.snd.snd.snd.snd
  have a := l.fst.snd.payRect e.fst r x b (fun i => ⟨(h i).2.1,(h i).2.2.1,(h i).2.2.2.1⟩)
  have y := e.snd.fst.payRect l.fst.fst s x b (fun i => (h i).2.2.2.2)
  exact (l.fst.paid x b).pair (a.pair (y.pair (l.snd.snd.snd.paid x b)))

end Courier
end NR15.Root.High
