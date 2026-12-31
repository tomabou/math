import NR53.WideLabCartonCalls
import NR53.WideLabBoardBound
import NR53.WideLabPackParts
import NR53.WideLabInvocationBlend

/-! Physical pivot height bounds both chosen-coordinate lists, including when all cut sets are empty. -/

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

theorem marks_count (n : ℕ) (f : Mem Bool) : (enumerate f n).1 = (marks n f).card :=
  parts_count n f

theorem active_bound
    (t : CutList l₁) (r₁ : tally σ + 4*Fintype.card V + 1 ≤ 16*η^12)
    (cl : Closing b₂.desk e B D k σ H)
    (q : Flip.Correct b₂.mainRequest (Spin.physical G) (inputColor b₂.desk.screen B D)
      (wholeList e B l₁ Z₀))
    (sz : b₂.dim = m)
    (hit : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Z₀) :
    (marks (Ledger.span n) b₂.mainRequest.2).card ≤ 48*η^12 ∧ b₂.active.1 ≤ 48*η^12 := by
  have g := (cl.bounds t).2
  have r := (Flip.planned q).sizes.2
  rw [Fintype.card_subtype] at r
  have u : (enumerate b₂.mainRequest.2 b₂.mainRequest.1.1).1 ≤ 48*η^12 := by
    exact (le_max_left _ _).trans (r.trans (by
      change 3*tally (inputColor b₂.desk.screen B D) ≤ _
      omega))
  rw [q.src.size,marks_count] at u
  refine ⟨u,le_trans ?_ u⟩
  let f : Fin m ↪ Fin (Ledger.span n) := e.trans (original n)
  have a := (enumerate_spec b₂.mask m).named
    (P:=Z₀.toFinset) (fun i => (List.mem_toFinset).trans (hit i).symm) rfl
  have b := (enumerate_spec b₂.mainRequest.2 (Ledger.span n)).named
    (P:=(wholeList e B l₁ Z₀).toFinset)
    (fun i => List.mem_toFinset.trans (q.mask i).symm) rfl
  have l : Z₀.toFinset.image f ⊆ (wholeList e B l₁ Z₀).toFinset := by
    intro j y
    obtain ⟨i,v,rfl⟩ := mem_image.mp y
    exact List.mem_toFinset.mpr ((real_iff B Z₀ e l₁ i).mpr (List.mem_toFinset.mp v))
  rw [Carton.active,sz,a.1,← marks_count,b.1,← card_image_of_injective _ f.injective]
  exact card_le_card l

end NR53.Wedge.Spin.Deferred.Ledger.Masks
