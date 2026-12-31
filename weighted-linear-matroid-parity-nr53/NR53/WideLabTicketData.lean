import NR53.WideLabRequestLocal
import NR53.WideLabPullExpense
import NR53.PriceTest

/-! Entry charges and elapsed durations for the three sorts of records on the merged tape. -/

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

abbrev Notice (F : Type) := ((Raw × Desk F) × Agenda.Plan × Mem ℕ) ×
  (Mem ℤ × Ids) × Mem Bool × Mem ℤ × Mem Bool

namespace Notice
variable (j : Notice F)

abbrev raw := j.1.1.1
abbrev desk := j.1.1.2
abbrev plan := j.1.2.1
abbrev lengths := j.1.2.2
abbrev prior := j.2.1.1
abbrev active := j.2.1.2
abbrev hidden := j.2.2.1
abbrev visible := j.2.2.2.1
abbrev mask := j.2.2.2.2

def boss (o : ℕ) := j.desk.item (j.raw.lower.key (j.raw.route.lowIndex o))
def root (o : ℕ) := decide (j.raw.route.lowIndex o = j.plan.last (j.boss o))
def test (o : ℕ) := j.raw.route.high o || j.root o
def choices := tab false j.raw.count j.test

def addend (o : ℕ) (u : Mem ℤ) (k : ℕ) : ℤ :=
  let i := j.active.2 k
  if j.raw.bit o i then u (j.raw.old i) else 0

def removed (o : ℕ) (u : Mem ℤ) : ℤ := ∑ k : Fin j.active.1, j.addend o u k.val

def make (o : ℕ) (shift : ℤ) : ℤ × ℤ :=
  let l := j.raw.route.lowIndex o
  let b := j.boss o
  if j.raw.route.high o then
    let f := j.raw.upper.flags (j.raw.route.origin o)
    (f.2.2.1,f.2.2.2.1)
  else if j.root o then
    (0-j.desk.fee b (j.desk.now b), (j.lengths (j.desk.log.route.2.2 b) : ℤ))
  else
    let f := j.raw.lower.flags l
    (f.2.2.1 - shift,f.2.2.2.1)

def times := tab (0,0) j.raw.count (fun o => j.make o (j.removed o j.prior))
def initial (i : ℕ) : ℤ :=
  let q := if j.hidden i then j.prior (j.raw.old i) else j.visible i
  if j.mask i then 0-q else q

def script : Script :=
  (sheet j.raw j.raw.plan,j.times,tab 0 j.raw.span j.initial)

def signAt (p i : ℕ) : ℤ := if i < p then 1 else -1

def grade (r p o : ℕ) : ℤ :=
  if j.raw.route.high o then signAt r (j.raw.upper.key (j.raw.route.origin o))
  else if j.root o then -(if j.desk.bit (j.desk.now (j.boss o)) then 1 else -1)
  else signAt p (j.raw.lower.key (j.raw.route.lowIndex o)) - j.removed o (signAt p)
end Notice

end NR53.Wedge.Spin.Deferred.Ledger.Masks
