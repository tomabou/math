import NR53.WideLabCircuitActive

/-! Each elementary stage stays in its own extended block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}
variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}

def player (ε : Fin n ↪ Y₀)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (g : V) : Circuit.Part F Y₀ := Circuit.direct ε (mat (U g)) (form (U g))

def oldMove (slots : Slots V ε₀) (B : Base V n) (g : V) : Circuit.Part F Y₀ :=
  Circuit.moving F (ε₀ (B.axis g)) (slots.src g)

def reshuffle (ε : Fin n ↪ Y₀) (D : V → Act F n) (g : V) :=
  Circuit.transport ε (D g).map

def correctionAt (ε : Fin n ↪ Y₀) (D : V → Act F n) (g : V) :=
  Circuit.join ε (D g).form

def newMove (slots : Slots V ε₀) (D : V → Act F n) (g : V) :=
  Circuit.moving F (ε₀ (D g).pin) (slots.dst g)

structure Isolated (slots : Slots V ε₀) (B : Base V n)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (D : V → Act F n) : Prop where
  old : ∀ g, Quiet (slots.cell B.area g) (player ε₀ U g)
  src : ∀ g, Quiet (slots.cell B.area g) (oldMove (F:=F) slots B g)
  body : ∀ g, Quiet (slots.cell B.area g) (reshuffle ε₀ D g)
  add : ∀ g, Quiet (slots.cell B.area g) (correctionAt ε₀ D g)
  dst : ∀ g, Quiet (slots.cell B.area g) (newMove slots D g)

theorem isolate (slots : Slots V ε₀) (h : ∀ g, Confined (U g) (B.area g))
    (v : ∀ g, B.legal g (D g)) : Isolated slots B U D := by
  have z (g i) := (slots.plain B.area g i).mpr
  refine ⟨fun g => .entrance (h g) (z g),fun g =>
    .moving (z _ _ (B.mem g)) ((slots.at_source ..).mpr rfl),fun g =>
    (Quiet.middle (v g) (z g)).1, fun g => (Quiet.middle (v g) (z g)).2,fun g =>
    .moving (z _ _ (v g).held.current) ((slots.at_destination ..).mpr rfl)⟩

/-! Reorder the serial factorization into the manuscript's four batches, preserving all contacts and every test vector. -/
def stages (slots : Slots V ε₀) (B : Base V n)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (D : V → Act F n) (l : List V) :=
  (Circuit.Part.series (player ε₀ U) l).serial
    ((Circuit.Part.series (oldMove slots B) l).serial
      ((Circuit.Part.series (reshuffle ε₀ D) l).serial
        ((Circuit.Part.series (correctionAt ε₀ D) l).serial
          (Circuit.Part.series (newMove slots D) l))))

theorem Isolated.stages (s : Isolated slots₀ B U D) (n₀ : l₀.Nodup) :
    united slots₀ B U D l₀ = Ledger.stages slots₀ B U D l₀ := by
  let u := player ε₀ U
  let x := oldMove (F:=F) slots₀ B
  let y := reshuffle ε₀ D
  let w := correctionAt ε₀ D
  let z₀ := newMove slots₀ D
  let a := fun g => (w g).serial (z₀ g)
  let b := fun g => (y g).serial (a g)
  let c := fun g => (x g).serial (b g)
  have d := slots₀.cells_separate B.apart
  have ha (g) : Quiet (slots₀.cell B.area g) (a g) := (s.add g).serial (s.dst g)
  have hb (g) : Quiet (slots₀.cell B.area g) (b g) := (s.body g).serial (ha g)
  have hc (g) : Quiet (slots₀.cell B.area g) (c g) := (s.src g).serial (hb g)
  have r : components slots₀ B U D = fun g => (u g).serial (c g) := by
    funext g
    exact gate_serial ..
  unfold united Ledger.stages
  rw [r,Quiet.gather s.old hc d n₀]
  unfold c
  rw [Quiet.gather s.src hb d n₀]
  unfold b
  rw [Quiet.gather s.body ha d n₀]
  unfold a
  rw [Quiet.gather s.add s.dst d n₀]

end Ledger

end NR53.Wedge.Spin.Deferred
