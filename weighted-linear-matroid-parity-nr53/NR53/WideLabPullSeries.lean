import NR53.WideLabPullMiddle
import NR53.WideLabCircuitScope

/-! Embed each current test into the visible part of the three-bank contact support. -/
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
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}
namespace Pull
variable {b₁ : ℕ} {rows : Grid F} {r₁ : Dual F (Fin (span n) → F)}
  {f₁ : Dual F (Fin m → F)} {u₁ : Shift F}

def gather (d : Desk F) (b : ℕ) (rows : Grid F) :=
  rectangle b (span d.width) (fun i j =>
    if decide (j < d.width) && d.screen.visible j then rows i (d.log.route.2.2 j) else 0)

theorem gathered (h : Closing d e B D k σ H)
    (v : Represents rows i₁ f₁) (p : i₁ < b₁) :
    Represents (gather d b₁ rows) i₁
      ((f₁.comp (Crop.take F e)).comp (Crop.take F (original n))) := by
  intro i
  rw [gather,h.width,rectangle_in _ p i.isLt,LinearMap.comp_apply]
  by_cases w : i ∈ Set.range (original n)
  · obtain ⟨j,rfl⟩ := w
    rw [Crop.take_axis,LinearMap.comp_apply]
    change (if decide (j.val < n) && d.screen.visible j.val then rows i₁ (d.log.route.2.2 j.val)
      else 0) = _
    by_cases q : j ∈ Set.range e
    · obtain ⟨l,rfl⟩ := q
      rw [Crop.take_axis]
      simp [h.table.live,h.stored.link.pos,v l]
    simp [h.table.dark q,Crop.take_out q]
  simp [(original_at _).not.mp w,Crop.take_out w]

/-! Compose both scalar shifts and the middle rectangular products. The passive stage changes only the alternating form. -/
def slide (o : Bool) (d : Desk F) (b : ℕ) (rows : Grid F) :=
  send b (d.shift o (blankBoard d.width)) rows

def lineUp (d : Desk F) (b : ℕ) (rows : Grid F) :=
  splitRows d b (slide true d b (gather d b rows))

def before (d : Desk F) (b : ℕ) (rows : Grid F) :=
  slide false d b (lineUp d b rows).post

def firstThree (B : Base V n) (D : V → Act F n) (l : List V) :=
  (marker B D false l).serial ((middleStep D l).serial
    ((formStep D l).serial (marker B D true l)))

theorem before_ok (h : Closing d e B D k σ H) (t : CutList l₀)
    (v : Represents rows i₁ f₁) (p : i₁ < b₁) :
    Represents (before d b₁ rows) i₁
      (((f₁.comp (Crop.take F e)).comp (Crop.take F (original n))).comp
        (firstThree B D l₀).transfer) := by
  have w : (blankBoard (F:=F) d.width).1 = span n := congrArg span h.width
  have y := sent h t (gathered h v p) p w true
  have b := reshuffled (u₀:=lineUp d b₁ rows) (i₁:=i₁) h t p w y
  have u := sent h t b p w false
  simp only [firstThree,Circuit.Part.serial,passive,LinearMap.comp_id]
  exact u

end Pull
end Ledger

end NR53.Wedge.Spin.Deferred
