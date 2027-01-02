import NR53.WideLabLedgerLineage
import NR53.CropForm

/-! Axis inclusion commutes with the selected pivot turns and localized contractions. -/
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
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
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

theorem teleport (e : Fin m ↪ Fin n) (i : Fin m) :
    Tracks e (flip F (e i)) (flip F i) := by
  have w : (coord F (e i)).comp (incl F e) = coord F i := by
    apply (Pi.basisFun F (Fin m)).ext
    intro j
    rw [Pi.basisFun_apply]
    change coord F (e i) (incl F e (axis F j)) = coord F i (axis F j)
    rw [incl_axis]
    simp [coord,axis,Pi.single_apply,e.injective.eq_iff]
  intro z
  rw [flip_apply,flip_apply,map_add,map_mul,into,cut_push,w]

theorem track_turn (e : Fin m ↪ Fin n) (i j : Fin m) :
    Tracks e (toggle F (Upper.turn (e i) (e j))) (toggle F (Upper.turn i j)) := by
  by_cases h : i = j
  · rw [Upper.turn,Upper.turn,ite_eq_left (congrArg e h),ite_eq_left h]
    exact fun _ => rfl
  rw [Upper.turn,Upper.turn,ite_eq_right (fun g => h (e.injective g)),ite_eq_right h]
  exact (teleport e i).chain (teleport e j)

theorem track_pair (e : Fin m ↪ Fin n) (A : Form F (Fin n → F)) :
    Tracks e (pairing A) (pairing (A.pull (incl F e))) :=
  fun z => A.natural (incl F e) z

theorem edge_at (e : Fin m ↪ Fin n) (a b : Fin m) (p : Fin n → ℤ) :
    edge (e a) (e b) p ∘ e = edge a b (p ∘ e) := by
  funext i
  simp [edge,switch,e.injective.eq_iff]

theorem gap_at (e : Fin m ↪ Fin n) (a b : Fin m) (p : Fin n → ℤ) :
    gap (e a) (e b) p = gap a b (p ∘ e) := by simp [gap,switch,e.injective.eq_iff]

end Ledger
end NR53.Wedge.Spin.Deferred
