import NR53.TieLabMidReceiptRelay
import NR53.TieLabGlueFinal

/-! The compact read on the restored forest gives one candidate per block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}

open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

variable {k : ℕ}

open Postorder.Split.Pages.Compressed

def press (n : ℕ) (x : Tableau F) (κ : Replace.Packet F) : Raise.Done F :=
  let X := stageJob n x κ
  (x,X.refreshed,(Pages.update x.1.2.1 X).1,spots (x.1.2.1,X))

def pressed (n : ℕ) (z : Cabinet F) (x : Tableau F) :=
  press n (prior n z x).1 (prior n z x).2

theorem ReaderReady.sound (b : ReaderReady n z x κ) :
    Splice.Sound n (press n x κ).2 :=
  ⟨rfl,Runs.from_update b.valid,correct_spots b.valid⟩

theorem BoardReady.ranked (b : BoardReady τ A w L J l s α Q B) :
    Glue.Ranked n s.start s.tape :=
  Glue.ordered (x:=Glue.plain n s.start s.tape) b.tape.played (fun _ _ => rfl)

end NR53.Repair.Actual.Middle
