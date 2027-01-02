import NR15.Roll.Expose
import NR15.Root.MdTilt
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
open Elim Crop Circuit NR53.Repair.Actual.Retie
variable {C P₀ : Matrix (Fin n) (Fin n) F} {T₀ : (Fin n → F) →ₗ[F] (Fin n → F)} {d₀ : Desk F}

variable {q₁ e₁ t t' w₁ w₂ : ℕ} {Y₁ : Grid F} {d₂ : Postorder.Split.Table}
  {J₁ : Mem (Bool × ℕ)} {R₁ : Mem ℕ} {tag₀ : Spin.Archive F (Fin n)}
open Contacts.Remap
open Repair.Actual
open NR15.Root.Shell
variable {N₂ H₂ a₃ h₂ M₂ j₂ : ℕ} {p₃ : Mem ℕ} {D₂ : Postorder.Split.Table}


open NR15.Root
theorem matched [NeZero n]
    (v : InputRules b.notice b.orders b.lit b.cold emb B B.axis (skeleton Γ)
      base b.upper b.tape Δ c D ρ π (forestForm M A₀) u σ π₀)
    (w : b.width = n) (c₁ : Pack.Checked n b.upper) (c₂ : Pack.Checked n b.tape)
    (y : Uses n b.upper M₁) (z : Uses n b.tape N₁) (l : CutList l₀)
    (saved : Saved B θ π₀ Γ U O) (fr : Frozen B U (Spin.physical H₀) (mat E))
    (op : dual (mat E) = NR15.Filtered.chain (NR15.Reel.step n b.tape) (fun _ => True) b.tape.1)
    (pack : Tilt.Pack n N₂ H₂ a₃ h₂ M₂ d r₁ π₀ s₀ b.tape D₂ p₃ b.cold)
    (dep : ∀ i ∈ c.hidden,
      ((range b.upper.1).filter (fun k => i ∈ Old.area n b.upper k)).card ≤ M₂*M₂)
    (h : ∀ k < b.tape.1, ∃ g, Old.area n b.tape k ⊆ B.area g)
    (qs : b.raw.plan.1 ≤ 64*n) (qr : b.raw.plan.1 ≤ H₂*H₂)
    (panel : NR15.Shuttle.Panel b.desk n (H₂*H₂) j₂) :
    Ready N₂ H₂ a₃ h₂ M₂ j₂ (launch N₂ H₂ a₃ h₂ M₂ b M₁ N₁ D₂ p₃) ∧
    ∃ rol, Rolled rol emb B U D l₀ ∧
    close (launch N₂ H₂ a₃ h₂ M₂ b M₁ N₁ D₂ p₃) = rol b.raw.plan.1 (b.probes M₁ N₁).1 := by
  have a := described v w c₁ c₂ y z
  have p := grouped b.raw.plan.1 (keys b.notice b.raw.plan)
  have e := fenced a p v.maps.sync dep h
  have m := a.covered p v.maps.sync v.maps.high v.maps.length v.close saved l
  constructor
  · refine ⟨rfl,?_,?_⟩
    · change NR15.Shuttle.Panel b.desk b.width (H₂*H₂) j₂
      rwa [w]
    change Shell.Ready b.width N₂ H₂ a₃ (h₂+1) M₂ b.raw.plan.1 b.tape D₂ p₃ b.cold
      (insert b.raw.plan.1 b.width (reps b.raw.plan.1 (keys b.notice b.raw.plan))
        (Pull.before b.desk b.raw.plan.1 (b.probes M₁ N₁).1))
    rw [w]
    exact ⟨inferInstance,_,pack.permit,pack.room.hinge,qs,qr,e,m⟩
  refine ⟨_,rolled v.close l saved fr,?_⟩
  rw [op]
  let R := reps b.raw.plan.1 (keys b.notice b.raw.plan)
  let G := Pull.before b.desk b.raw.plan.1 (b.probes M₁ N₁).1
  change expose b.raw.plan.1 b.width R G
    (transform b.width N₂ H₂ a₃ (h₂+1) M₂ b.raw.plan.1 b.tape D₂ p₃ b.cold
      (insert b.raw.plan.1 b.width R G)) = _
  rw [w]
  exact a.complete p v.close l pack.permit pack.room.hinge qs qr


end NR53.Wedge.Spin.Deferred.Nested.Returning
