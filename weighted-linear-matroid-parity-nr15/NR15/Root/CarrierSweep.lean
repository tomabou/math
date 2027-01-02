import NR15.Root.CarrierReply

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}

def absent (y : Wires.Result F) := decide ((black y).1 = 0)

def side (y : Wires.Result F) (a m : ℕ) (U : Grid F) :=
  if absent y then U else tab (fun _ => 0) m (fun i => small y a (U i) (U i))

def sweep (y : Wires.Result F) (a m : ℕ) (s : Stack) (U : Grid F) :=
  scatter s (side y a m U) fun i => large y a (U (s.2 i)) (U (s.2 i))

def spread (y : Wires.Result F) (a q : ℕ) (V : Grid F) :=
  tab (fun _ => 0) q (fun i => large y a (V i) (V i))

def sideFee (y : Wires.Result F) (m : ℕ) :=
  if absent y then 0 else m*(light y+1)
def sweepFee (y : Wires.Result F) (m : ℕ) (s : Stack) :=
  sideFee y m + s.1*(bulk y+1)
def spreadFee (y : Wires.Result F) (q : ℕ) := q*(bulk y+1)

abbrev Span (F : Type) := ((Wires.Result F × ℕ) × ℕ × Stack) × Grid F

theorem quick_side :
    Quick F (fun x : Span F => sideFee x.1.1.1 x.1.2.1)
      (fun x => side x.1.1.1 x.1.1.2 x.1.2.1 x.2) := by
  apply Quick.choice (show Fixed F (fun x : Span F => absent x.1.1.1) by circuit)
    (Quick.fixed (fun _ => 0) (show Fixed F (fun x : Span F => x.2) by circuit))
  apply Ledger.table (d:=fun x : Span F => light x.1.1.1) (n:=fun x => x.1.2.1) (g:=fun _ _ => (0 : F)) (by circuit) (by circuit)
  case a => exact fun _ => le_rfl
  exact quick_small.compose
    (show Fixed F (fun x : Span F × ℕ => (x.1.1.1.1,x.1.1.1.2,x.1.2 x.2,x.1.2 x.2)) by circuit)

theorem quick_sweep :
    Quick F (fun x : Span F => sweepFee x.1.1.1 x.1.2.1 x.1.2.2)
      (fun x => sweep x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) := by
  apply quick_scatter (d:=fun x => bulk x.1.1.1) (by circuit)
  · exact Paid.mono quick_side (fun _ => by simp [sweepFee]; positivity)
  · exact quick_large.compose
      (show Fixed F (fun x : Span F × ℕ => (x.1.1.1.1,x.1.1.1.2,
        x.1.2 (x.1.1.2.2.2 x.2),x.1.2 (x.1.1.2.2.2 x.2))) by circuit)
  exact fun _ => Nat.le_add_left _ _

theorem quick_spread :
    Quick F (fun x : Span F => spreadFee x.1.1.1 x.1.2.1)
      (fun x => spread x.1.1.1 x.1.1.2 x.1.2.1 x.2) := by
  apply Ledger.table (d:=fun x : Span F => bulk x.1.1.1) (n:=fun x => x.1.2.1) (g:=fun _ _ => (0 : F)) (by circuit) (by circuit)
  case a => exact fun _ => le_rfl
  exact quick_large.compose
    (show Fixed F (fun x : Span F × ℕ => (x.1.1.1.1,x.1.1.1.2,x.1.2 x.2,x.1.2 x.2)) by circuit)

end NR15.Root.Carrier
