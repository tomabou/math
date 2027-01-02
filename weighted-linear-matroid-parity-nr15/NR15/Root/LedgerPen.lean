import NR15.Root.LedgerShadePay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Vault
variable {X Y F : Type} [Field F] [DecidableEq F]

abbrev Pen (F : Type) := ℕ × Stack × Mem (Ink F)
abbrev Hand (F : Type) := Pen F × ℕ × ℕ

def paid (x : Pen F) := x.2.1.1*(x.1+1)
def get (x : Pen F) := posted x.1 x.2.1 x.2.2

theorem quick_get : Quick F paid (get (F:=F)) :=
  (quick_fill (f:=fun _ j _ => j+1)
    (show Fixed F (fun x : Pen F => x.1) by circuit)
    (show Fixed F (fun x : Pen F => x.2.1) by circuit)
    (show Fixed F (fun x : Pen F => x.2.2) by circuit)
    (show Fixed F (fun _ : Pen F => (0:ℕ)) by circuit) (by circuit)).pair
  (quick_fill (f:=fun (x : Pen F) j => (x.2.2 j).2.2)
    (show Fixed F (fun x : Pen F => x.1) by circuit)
    (show Fixed F (fun x : Pen F => x.2.1) by circuit)
    (show Fixed F (fun x : Pen F => x.2.2) by circuit)
    (show Fixed F (fun _ : Pen F => (0:F)) by circuit) (by circuit))

def handCost (x : Hand F) := (x.1.2.1.1+1)*(x.1.1+1)
def sign (x : Hand F) :=
  let d := get x.1
  (d,marked x.1.1 d x.2.1 x.2.2)

theorem quick_sign : Quick F handCost (sign (F:=F)) := by
  let t := fun x : Hand F => handCost x
  have p : Quick F t (fun x => get x.1) :=
    (Quick.fixed t (F:=F) (show Fixed F (fun x : Hand F => x.1) by circuit)).after
      quick_get (fun _ => Nat.mul_le_mul_right _ (Nat.le_succ _))
  let f (x : (Hand F × Sheet F) × ℕ) :=
    (decide (x.1.2.1 x.2 ≠ 0) || decide (x.2 = x.1.1.2.1)) || decide (x.2 = x.1.1.2.2)
  have y : Quick F (fun x : Hand F × Sheet F => x.1.1.1)
      (fun x => marked x.1.1.1 x.2 x.1.2.1 x.1.2.2) :=
    Index.tabQuick (by circuit) (by circuit) (show Fixed F f by unfold f; circuit)
  exact p.pair (p.step (y.enlarge (fun _ =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))

end NR15.Root.Ledger
