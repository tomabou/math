import NR53.WideLabCartonBinding
import NR53.PageBound
import NR53.WideLabPackBound

/-! The lower tape uses the true row support, followed only by virtual root fences and watched points. -/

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

theorem lights_card (n p : ℕ) : (Bands.rowSet n (lights n p)).card ≤ p := by
  have f : (Bands.rowSet n (lights n p)).image Fin.val ⊆ range p := by
    intro i h
    obtain ⟨j,l,rfl⟩ := mem_image.mp h
    have q := (mem_filter.mp l).2
    change tab false n (fun i => decide (i < p)) j.val = true at q
    rw [tab_in _ _ j.isLt,decide_eq_true_eq] at q
    exact mem_range.mpr q
  simpa only [card_range,card_image_of_injective _ Fin.val_injective] using card_le_card f

theorem low_card (z : Postorder.Job F) (p : ℕ) (u w : Ids)
    (s : Bands.Compact z.width (lights z.width p) z.1)
    (v : Strata (Pack.lower z p u w) n r) :
    (Pack.lower z p u w).table.1 ≤ (4*p+2)+2*u.1+w.1 := by
  have e := stops_bound (x:=z) s
  have x := (parts_count z.count (edgeBits (lights z.width p) z)).symm
  change _ = (stops (lights z.width p) z).1 at x
  exact v.card.trans (Nat.add_le_add_right ((fences_card ..).trans
    (Nat.add_le_add_right ((x.trans_le e).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (lights_card ..)) _)) _)) _)

theorem Carton.low_card
    (a : b₂.width = n) (b : b₂.height = p)
    (s : Bands.Compact n (lights n p) b₂.tape) (v : Strata b₂.low n p) :
    b₂.low.table.1 ≤ (4*p+2)+2*b₂.cut.1+b₂.active.1 := by
  have t : (archiveJob b₂.tape).width = n := Carton.tape_size a
  have s₀ : Bands.Compact (archiveJob b₂.tape).width
      (lights (archiveJob b₂.tape).width b₂.height) (archiveJob b₂.tape).1 := by
    rw [t,b];exact s
  refine (NR53.Wedge.Spin.Deferred.Ledger.Masks.low_card (archiveJob b₂.tape) b₂.height b₂.orders.plan.ends b₂.requests s₀ v).trans ?_
  rw [b]
  exact le_rfl

theorem Carton.high_card
    (v : Strata b₂.high m r) : b₂.high.table.1 ≤ b₂.upper.ranges.1.1 + b₂.cut.1 :=
  v.card.trans (Nat.add_le_add_right (pin_bound (tips b₂.upper.ranges.1) b₂.high.count) _)

end NR53.Wedge.Spin.Deferred.Ledger.Masks
