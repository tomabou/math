import NR53.InitLabPeriodUnpacked
import NR53.InitLabPeriodWindowBounds
import NR53.InitLabPeriodRestaged
import NR53.InitLabPeriodResilient

/-! One reentry record supplies the next search, the numerical clock, and a compressed directory for every later point in the period. -/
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
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}

namespace Reentry

structure Armed (z₀ : Reentry F) (τ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n)
    (root : Fin n → Fin n) (Ω : Form F (Fin n → F)) (P : FamilyOut F (Fin n))
    (opt : ℕ × ℕ × Bool) (rank H N : ℕ)
    {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} (R : Hubs D₀ V)
    (pieces : V → FamilyOut F (Fin n)) : Prop where
  window : WindowBounds n m rank z₀.bound z₀.span z₀.elapsed N opt
  rows : z₀.restored.1.1.1.1.1.2 ≤ rank
  station : Stationed z₀.stock z₀.addr (ticket τ) z₀.span z₀.bound H z₀.elapsed N
    (z₀.pins n) z₀.startData z₀.restored
  resilient : Resilient n z₀.stock H z₀.restored
  unpacked : z₀.Unpacked
  restaged : Restaged (a₁:=a₁) τ z₀.restored z₀.stock z₀.addr root
    z₀.file.table opt Ω P R pieces

namespace Armed
variable {rank : ℕ} {z₀ : Reentry F}
  (h₀ : Armed (a₁:=a₁) z₀ τ₁ root Ω P opt rank H N R pieces)
include h₀

theorem stage :
    Stock.Stage R z₀.restored z₀.stock (Mark.color (layout τ₁) root
      {i | z₀.stock.virtual i.val = true} (leafPrice n (z₀.stock.strip z₀.restored)))
      z₀.addr (Bottom.names z₀.restored) root
      (Bottom.refresh (z₀.stock.strip z₀.restored) z₀.file.table)
      (dummyRow τ₁) (mate τ₁) r a₁ (Units τ₁) opt H N z₀.bound :=
  (h₀.window.launch h₀.station h₀.restaged.trace h₀.restaged.keys
    h₀.restaged.visible h₀.restaged.entry h₀.rows).1

end Armed
end Reentry
end Bound

end NR53.Branched.Rescan.Period
