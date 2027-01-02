import NR53.WideLabBoardColor

/-! Use one principal transform on selected real positions and both mandatory positions, then forget the mandatory slots. -/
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
open Branched.Rescan.Period.Hidden
variable {δ : ℝ} {X₁ : Type} [Fintype X₁] {τ₁ : Reprice.Task X₁ n}
  {W₀ : Fin n → Fin n → F} {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {E₁ : (Fin n → F) ≃ₗ[F] (Fin n → F)} {board₀ : Flip.Board F}
variable {mask : Mem Bool} {x₁ : Desk F × Flip.Board F}
  {G₂ : Form F (Fin (span n) → F)} {σ' : Fin (span n) → Bool}
  {u₃ : Fin (span n)} {X₂ : List (Fin (span n))}
  {K₁ : Form F (Fin m → F)} {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ}
  {u₂ : J → Tables} {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F}
  {d₂ : J → Desk F} {a₃ : Tables} {mask₂ : J → Mem Bool}

abbrev LiftIn (F : Type) := Desk F × Flip.Board F
def currentWidth (x : LiftIn F) := x.1.1.2.2.1
def currentColor (x : LiftIn F) (i : ℕ) := x.2.2.1 (x.1.log.route.2.1 i)
def currentCell (x : LiftIn F) (i j : ℕ) :=
  Flip.cell x.2 (x.1.log.route.2.1 i) (x.1.log.route.2.1 j)
def trimmed (x : LiftIn F) := Circuit.paint currentWidth currentColor currentCell x

theorem Closing.trimmed (h₀ : Closing d e B D k σ H)
    (q : Flip.Encodes board (physical G₂) σ')
    (a : (physical G₂).submatrix (e.trans (original n)) (e.trans (original n)) = physical K₁) :
    Flip.Encodes (Ledger.trimmed (d,board)) (physical K₁) (σ' ∘ e.trans (original n)) := by
  refine Circuit.colored (x:=(d,board)) (w:=currentWidth) (c:=currentColor) (h:=currentCell)
    h₀.board.size ?_ ?_ ?_
  · intro i
    change board.2.1 (d.log.route.2.1 i.val) = _
    rw [h₀.stored.link.label]
    exact q.color (e.trans (original n) i)
  · intro i j _
    change Flip.cell board (d.log.route.2.1 i.val) (d.log.route.2.1 j.val) = _
    rw [h₀.stored.link.label,h₀.stored.link.label,← a]
    exact q.read (original n (e i)) (original n (e j))
  rw [← a]
  exact fun i j z => q.graded _ _ z

def request (d : Desk F) (b : Flip.Board F) (mask : Mem Bool) : Flip.Request F :=
  (b,withdrawn d mask)

def checkout (d : Desk F) (b : Flip.Board F) (mask : Mem Bool) :=
  trimmed (d,Flip.run (request d b mask))

theorem Closing.correct (h₀ : Closing d e B D k σ H) (l : CutList l₀)
    (v : ∀ i : Fin m, mask i.val = true ↔ i ∈ Z₀)
    (y : Flip.Encodes board (physical G₂) (inputColor d.screen B D))
    (a : (wholeList e B l₀ Z₀).Nodup)
    (r : Regular (corner (physical G₂) (wholeList e B l₀ Z₀))) :
    Flip.Correct (request d board mask) (physical G₂) (inputColor d.screen B D)
      (wholeList e B l₀ Z₀) :=
  ⟨y,h₀.mask_at v l,a,r⟩

theorem Closing.checkout (h₀ : Closing d e B D k σ H)
    (q : Flip.Correct (request d board mask) (physical G₂) (inputColor d.screen B D)
      (wholeList e B l₀ Z₀))
    (w : ∀ R, Principal (wholeList e B l₀ Z₀) (physical G₂) R →
      R.submatrix (e.trans (original n)) (e.trans (original n)) = physical K₁) :
    Flip.Encodes (Ledger.checkout d board mask) (physical K₁) (finalColor d.screen B D l₀ e Z₀) := by
  obtain ⟨G,_,_,p,_⟩ := Spin.root q.nodup q.legal
  exact h₀.trimmed (Flip.correct q p (G.table_alt _)) (w _ p)

end Ledger
end NR53.Wedge.Spin.Deferred
