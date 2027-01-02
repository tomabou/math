import NR15.Roll.Nominal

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


local notation "box₀" => B.sockets.cell B.area
local notation "Z₁" => Fin (Ledger.span n)
variable {L₁ : Set (Fin (Ledger.span n))} {z : Fin (Ledger.span n) → F}

theorem walk {r : V → Circuit.Part F (Fin (Ledger.span n))}
    (a : ∀ g, Quiet (box₀ g) (r g))
    (v : Deferred.supported (box₀ g) z) (l : List V) :
    Deferred.supported (box₀ g) ((Circuit.Part.series r l).transfer z) := by
  induction l generalizing z with
  | nil => exact v
  | cons h l ih =>
    apply ih
    by_cases e : g = h
    · subst h
      intro i u
      rw [(a g).row _ u]
      exact v _ u
    have p := B.sockets.cells_separate B.apart g h e
    have t : ∀ i ∈ box₀ h, z i = 0 := fun i x => v _ (fun y => Set.disjoint_left.mp p y x)
    rwa [(a h).idle t]

theorem restricted (h : Closing d₀ emb B D k σ H)
    (v : Saved B θ π₀ Γ U O) (l : List V) (a : j₀ ∈ B.area g) :
    Deferred.supported (B.area g)
      (Crop.take F emb (Crop.take F (original n) ((Pull.firstThree B D l).transfer
        (axis F (original n j₀))))) := by
  have t := Ledger.isolate B.sockets v.off h.valid
  have u : original n j₀ ∈ box₀ g := (B.sockets.plain ..).mpr a
  have r := walk t.src (Deferred.supported.basis (F:=F) u) l
  have s := walk t.body r l
  have y := walk t.add s l
  have w := walk t.dst y l
  intro j z
  exact w (original n j) (mt (B.sockets.plain ..).mp z)


end NR53.Wedge.Spin.Deferred.Nested.Returning
