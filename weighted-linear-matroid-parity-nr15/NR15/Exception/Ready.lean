import NR15.Root.MdRanges
import NR15.Exception.Target
import NR15.Tier.ArSpeed
import NR15.Tier.JdGate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {Z J : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "Γ" => orderTag n κ


open NR53.Skew Hubs NR53.Postorder NR53.Contacts.Remap

structure Cells (n d N H b Q : ℕ) [NeZero n] (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (μ : Fin n → Prop) (Z : Finset (Fin n)) (g : Fin n → Fin n) : Prop where
  marked : ∀ i, μ i → i ∈ Z
  budget : b * Z.card ≤ H * Q
  crowded : Crowded κ Z g 2000
  hits : ∀ i, ((range D.1).filter fun u => g (Old.pin n κ (Runs.tip D u)) = i ∧
    Reel.flagged κ μ (Runs.tip D u)).card ≤ 6 * b
  equal : ∀ t < κ.1, ∀ i ∈ Old.area n κ t, g i = g (Old.pin n κ t)
  black : ∀ t < κ.1, ∀ i ∈ Old.area n κ t, (univ.filter (fun j => g j = g i ∧ j.val < d)).card ≤ b
  total : ∀ t < κ.1, ∀ i ∈ Old.area n κ t, (univ.filter (fun j => g j = g i)).card * (H*H) ≤ 2*N*b

structure Ready (n d N H b Q : ℕ) [NeZero n] (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p : Mem ℕ) (μ : Fin n → Prop) (s m : Mem Bool) (w : Mem ℕ) : Prop where
  width : n ≤ N
  rows : d ≤ n
  rank : H * H ≤ N
  height : d ≤ H * H
  splits : D.1 ≤ H * H
  length : κ.1 ≤ N
  pos : 0 < b
  limit : b ≤ H
  marked : ∀ i : Fin n, s i.val = true ↔ μ i
  raw : NR15.Root.Slice.Raw n (rowBits n d) κ D p
  record : ∃ α π p' P A,
      Spin.Kept (orderTag n κ).Known true 0 α π p' (signs (rowBits n d)) P A ∧ κ.1 = α.nodes
  cells : ∃ Z g, (∀ i : Fin n, m i.val = true → i ∈ Z) ∧
      (∀ i : Fin n, w i.val = (g i).val) ∧ Cells n d N H b Q κ D μ Z g

def Valid (n d N H b Q : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (s m : Mem Bool) (w : Mem ℕ) :=
  ∃ (_ : NeZero n) (μ : Fin n → Prop), NR15.Exception.Ready n d N H b Q κ D p μ s m w

def request (n d b : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (s m : Mem Bool) (w : Mem ℕ) (V : Grid F) :=
  ((n,d,b),(κ,D,p),s,m,w,V)


end NR15.Exception
