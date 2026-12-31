import NR53.WideLabDocketRepair
import NR53.LapwingFreightPacket
import NR53.TieLabObserveLeaves

/-! Two watch lists split old runs exactly where a subsequent endpoint probe can change. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut

variable {z : Sheet}

variable {a₀ : Raw}

open Agenda Pack

open Replace.Adaptive
variable {s : Script} {x y : Grid F}

variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}

variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}

variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns

variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}

variable {g₁ g₂ : V} {h₁ : ℕ}

open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}

variable {v₀ v₁ : Extension F}

variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}

open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}

variable {w₁ d₁ t₁ : ℤ}

open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}

variable {n₀ : Notice F}

open Postorder.Split.Pages

variable {u₂ u₃ : Stubs F}

variable {rol : ℕ → Grid F → Grid F}
  {A₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {C : Matrix (Fin n) (Fin n) F}

variable {r₀ : Bool} {χ₁ τ₁ : Fin m → ℤ} {Q : FamilyOut F (Fin m)}
    {X₁ : Upper (Fin m)} {β : Spin.Structure (Fin m)}

open Branched.Rescan.Period Phys Reader Front
variable {x₂ : Cabinet F} {a₂ : Tables} {b₀ : Flip.Board F} {y₁ : Bound.Reentry F}
  {o₁ : Mem Bool × Ledger.Output F} {u₄ : Ids}

def imageIds (f : Mem ℕ) (u : Ids) : Ids := (u.1,tab 0 u.1 fun k => f (u.2 k))

def archiveJob (ω : Replace.Packet F) : Postorder.Job F :=
  (ω,fun _ => 0,fun _ => false,fun _ _ => 0)

abbrev Carton (F : Type) :=
  ((Front.Cabinet F × Tables × Flip.Board F) × Desk F) × Bound.Reentry F × Mem Bool × Ledger.Output F

namespace Carton
variable (b : Carton F)
abbrev cabinet := b.1.1.1
abbrev height := b.cabinet.1.1.1.1.1.2
abbrev width := b.cabinet.1.1.1.1.1.1
abbrev tables := b.1.1.2.1
abbrev board := b.1.1.2.2
abbrev desk := b.1.2
abbrev upper := b.2.1
abbrev mask := b.2.2.1
abbrev output := b.2.2.2
abbrev dim := b.upper.width
abbrev lib := Hidden.keep b.tables b.cabinet
abbrev tape := Collect.extract (Roll.layer b.lib)
abbrev cut := b.desk.log.list
abbrev old := b.desk.log.route.2.1
abbrev current := b.desk.log.route.2.2

def orders : Agenda.Files :=
  (( (b.upper.source.count,b.upper.source.flags),(b.tape.1,b.tape.2.1.2) ),
    b.cut,b.desk.item,b.current)

def watch := imageIds b.current b.cut
def active := enumerate b.mask b.dim
def requests := imageIds b.old b.active
def high := Pack.upper b.upper.source b.upper.ranges b.watch
def low := Pack.lower (archiveJob b.tape) b.height b.orders.plan.ends b.requests
def raw : Raw := ((Agenda.layout b.orders,b.dim),(b.high,b.low),b.old)
def prior := Branched.Window.leaf (Repair.Actual.Observed.depot (Uncut.thin b.cabinet))
def notice : Notice F :=
  (((b.raw,b.desk),b.orders.plan,b.upper.lengths),
   (b.prior,b.active),b.upper.hidden,b.upper.source.table.2,b.mask)
end Carton

end NR53.Wedge.Spin.Deferred.Ledger.Masks
