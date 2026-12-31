import NR53.InitLabPeriodPacedStock
import NR53.OrioleRootFee
import NR53.OrioleRootOwners

/-! All inputs to the next exchange are obtained by one deterministic program from the projected scan image. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
variable {Q : ι → ℕ} {X₀ : Type}

namespace Bound
namespace Reentry
variable (a₀ : ι → Reentry F) (g : ∀ i, (a₀ i).Unpacked)

def context (z₀ : Reentry F) :=
  (Bottom.refresh (z₀.stock.strip z₀.restored) z₀.file.table,z₀.addr,Bottom.names z₀.restored)

abbrev Output (F : Type) := ((Stock F × Cabinet F) × Slim.Start F) ×
  Cabinet F × (Tableau F × Addr × Mem ℕ) × Cabinet F

def output (z₀ : Reentry F) : Output F :=
  (((Stock.noBook z₀.stock,z₀.restored),z₀.saved),Uncut.thin z₀.restored,
    z₀.context,Uncut.thin (z₀.stock.strip z₀.restored))

include g

theorem paid_context :
    Paced F a₀ (context ∘ a₀) (price ∘ a₀) (delay ∘ a₀) := by
  have h := budget a₀
  have u₁ := Paced.input (F:=F) (T:=price ∘ a₀) (Q:=delay ∘ a₀) (a:=a₀)
  have p₁ := (paid_strip a₀ g).thenPaid (Bottom.paid_prices _ h (fun i => (a₀ i).axes))
  have n₀ := (paid_restored a₀ g).thenPaid (Bottom.paid_names _ h (fun i => (a₀ i).axes))
  have z := u₁.fst.fst.fst.fst.fst.snd.fst.fst
  exact (z.pair p₁).pair (u₁.fst.snd.fst.pair n₀)

theorem program :
    Paced F a₀ (output ∘ a₀) (price ∘ a₀) (delay ∘ a₀) :=
  (((paid_stock a₀ g).pair (paid_restored a₀ g)).pair ((paid_saved a₀ g).paced _)).pair
    ((thin_restored a₀ g).pair ((paid_context a₀ g).pair (thin_strip a₀ g)))

end Reentry
end Bound

end NR53.Branched.Rescan.Period
