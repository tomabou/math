import NR15.Root.LedgerTable

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Vault
variable {X Y F : Type} [Field F] [DecidableEq F]

abbrev Entry (F : Type) := Stack × Sheet F × Vault.Product F
abbrev Seek (F : Type) := (Stack × Sheet F × Grid F) × Stack
abbrev Final (F : Type) := (Stack × Sheet F × Grid F) × Mem ℕ
abbrev Round (F : Type) := Entry F × Stack

def fee (x : Round F) := (x.1.1.1+x.2.1+1)*(x.1.1.1+1)

theorem quick_panel :
    Quick F (fun x : Entry F => x.1.1 * (x.1.1+1))
      (fun x => panel x.1 x.2.1 x.2.2) := by
  let f (x : Entry F × ℕ) (j : ℕ) := x.1.2.2.1 x.2 j
  exact table (d:=fun x => x.1.1)
    (show Fixed F (fun x : Entry F => x.1.1) by circuit)
    (show Fixed F (fun _ : Entry F => fun _ : ℕ => (0:F)) by circuit)
    (quick_sum (f:=f)
      (show Fixed F (fun x : Entry F × ℕ => x.1.1) by circuit)
      (show Fixed F (fun x : Entry F × ℕ => x.1.2.1) by circuit) (by unfold f; circuit))
    (fun _ => le_rfl)

theorem quick_pick :
    Quick F (fun x : Seek F => x.2.1*(x.1.1.1+1))
      (fun x => sampleKey x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  let A := (Seek F × ℕ) × Mem ℕ
  let f (x : A) :=
    event x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 (x.1.1.2.2 x.1.2)
  let r (x : A) := Board.paintAll (f x) x.2 x.1.1.1.1.1
  apply Quick.loop (s:=fun x : Seek F => seek x.1.1 x.1.2.1 x.1.2.2 x.2)
    (r:=r) (n:=fun x => x.2.1) (by circuit) (d:=fun x => x.1.1.1) _
    _ (fun _ _ _ => rfl) (fun _ => le_rfl)
  · exact Quick.fixed _ (show Fixed F (fun _ : Seek F => fun _ : ℕ => (0:ℕ)) by circuit)
  exact Board.quick_paint (f:=f)
    (show Fixed F (fun x : A => x.1.1.1.1.1) by circuit) (by circuit)
    (by unfold f; circuit)

theorem quick_final :
    Quick F (fun x : Final F => x.1.1.1)
      (fun x => weights x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  exact quick_scatter (b:=fun x : Final F => x.1.1.1) (d:=fun _ => 0)
    (show Fixed F (fun x : Final F => x.1.1) by circuit)
    (Quick.fixed _ (show Fixed F (fun _ : Final F => fun _ : ℕ => (0:F)) by circuit))
    (f:=fun x i => x.1.2.2 i (x.2 (x.1.2.1.1 (x.1.1.2 i))+1))
    (Quick.fixed _ (by circuit)) (by simp)

end NR15.Root.Ledger
