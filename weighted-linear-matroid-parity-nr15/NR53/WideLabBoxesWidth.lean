import NR53.WideLabBoxesStops
import NR53.WideLabBoxesActive
import NR53.WideLabAgendaCounts
import NR53.WideLabPullExpense

/-! Uniform dimension estimates used by all scalar and blocked programs of the release. -/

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

variable {b₂ : Carton F}

variable {η N : ℕ} {l₂ : Ordinary.Answer}
open Front.Pile

structure Size (b : Carton F) (η N : ℕ) (δ : ℝ) : Prop where
  original : Hidden.Ticket b.width b.height η N b.cabinet b.tables b.board
  screen : b.dim ≤ b.width
  main : b.mainRequest.1.1 = Ledger.span b.width
  ext : b.desk.log.route.1 = b.width
  old : b.tape.1 ≤ N
  new : b.upper.source.count ≤ 100*N
  total : b.raw.count = b.orders.total
  list : b.cut.1 ≤ η^12
  cuts : b.upper.ranges.1.1 ≤ 38*η^12
  high : b.high.table.1 ≤ 128*η^12
  low : b.low.table.1 ≤ 128*η^12
  num : b.raw.plan.1 ≤ 256*η^12
  changes : b.active.1 ≤ 48*η^12
  touched : (marks b.mainRequest.1.1 b.mainRequest.2).card ≤ 48*η^12
  first : (b.main.assay b.notice.script.1).Accepted
  second : (b.ordinary.assay b.notice.script.1).Accepted
  live : 0 < b.high.table.1 → 0 < b.dim
  back : 0 < b.low.table.1 → 0 < b.width
  charge : Pull.Allow b.width b.height η N b.cabinet b.tables b.board b.desk
    b.raw.plan.1 b.probes.1 δ

theorem wide_positive (y : Pegged μ ω) (v : Pack.Checked n ω)
    (h : 0 < μ.table.1) : 0 < n := by
  have l : 0 < ω.1 := by
    by_contra! t
    have e : μ.count = 0 := (show μ.count = ω.1 from congrArg Prod.fst y).trans (by omega)
    rw [Pack.Strip.table,parts_count,e] at h
    unfold Pack.marks at h
    simp at h
  obtain ⟨j,_,_⟩ := v.unit l
  exact (Nat.zero_le _).trans_lt j.isLt

theorem Size.report (v : Size b₂ η N δ) :
    b₂.notice.script.count ≤ 200*N ∧ b₂.notice.script.width ≤ b₂.width ∧
      b₂.notice.script.cuts.1 ≤ 256*η^12 := by
  refine ⟨?_,v.screen,v.num⟩
  change b₂.raw.count ≤ _
  rw [v.total]
  change b₂.upper.source.count + b₂.tape.1 ≤ _
  have := v.new
  have := v.old
  omega

end NR53.Wedge.Spin.Deferred.Ledger.Masks
