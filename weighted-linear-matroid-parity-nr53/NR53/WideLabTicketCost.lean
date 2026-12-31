import NR53.WideLabTicketData
import NR53.WideLabMasksReader
import NR53.WideLabLedgerDeskInstructions

/-! Constant-cost tests and scalar record assembly. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Notice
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

variable {z₃ : X → Notice F} {y₃ : X → ℕ}

theorem fixed_count (q : Fixed F z₃) : Fixed F (fun x => (z₃ x).raw.count) :=
  let t := q.fst.fst.fst.fst.fst.fst
  t.fst.inc t.snd

theorem fixed_boss (q : Fixed F z₃) (t : Fixed F y₃) :
    Fixed F (fun x => (z₃ x).boss (y₃ x)) := by
  let a := q.fst.fst.fst
  let y := a.fst.fst
  let u := (y.snd.snd.get t).dec y.fst.fst
  exact Desk.fixed_item q.fst.fst.snd (a.snd.fst.snd.fst.snd.get u).fst

theorem fixed_root (q : Fixed F z₃) (t : Fixed F y₃) :
    Fixed F (fun x => (z₃ x).root (y₃ x)) := by
  let y := q.fst.fst.fst.fst.fst
  let u := (y.snd.snd.get t).dec y.fst.fst
  exact u.eq ((q.fst.snd.fst.snd.get (fixed_boss q t)).snd.fst.dec (.num 1))

theorem fixed_test (q : Fixed F z₃) (t : Fixed F y₃) :
    Fixed F (fun x => (z₃ x).test (y₃ x)) := by
  let y := q.fst.fst.fst.fst.fst
  exact ((y.snd.snd.get t).lt y.fst.fst).either (fixed_root q t)

theorem fixed_initial (q : Fixed F z₃) (t : Fixed F y₃) :
    Fixed F (fun x => (z₃ x).initial (y₃ x)) := by
  let y := q.snd.snd
  let u := (y.fst.get t).branch (q.snd.fst.fst.get (q.fst.fst.fst.snd.snd.get t)) (y.snd.fst.get t)
  exact (y.snd.snd.get t).branch ((Fixed.int 0).minus u) u

theorem fixed_make {f : X → ℤ} (q : Fixed F z₃) (t : Fixed F y₃) (p : Fixed F f) :
    Fixed F (fun x => (z₃ x).make (y₃ x) (f x)) := by
  let a := q.fst.fst.fst
  let d := q.fst.fst.snd
  let y := a.fst.fst
  let o := y.snd.snd.get t
  let u := o.dec y.fst.fst
  let b := fixed_boss q t
  let j := d.fst.fst.fst.snd.snd.get b
  let w := (d.fst.fst.snd.snd.snd.get (Desk.fixed_item d b)).fst.fst.fst.snd.get
    (Desk.fixed_now d b)
  let f₀ := (a.snd.fst.fst.fst.snd.get o).snd.snd
  let f₁ := (a.snd.fst.snd.fst.snd.get u).snd.snd
  exact (o.lt y.fst.fst).branch (f₀.fst.pair f₀.snd.fst)
    ((fixed_root q t).branch (((Fixed.int 0).minus w).pair (q.fst.snd.snd.get j).asInt)
      ((f₁.fst.minus p).pair f₁.snd.fst))

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Notice
