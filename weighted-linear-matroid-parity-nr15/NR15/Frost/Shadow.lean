import NR15.Frost.Layer
import NR53.UncutThin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

structure Shade (d : ℕ) (a₀ a₁ : Pile F) : Prop where
  thin : thinPile a₀ = thinPile a₁
  live : ∀ i, d ≤ i → i < a₀.2.1 → a₀.2.2 i = a₁.2.2 i

namespace Shade
variable (a' : Shade d a₀ a₁)
include a'

theorem length : a₀.1 = a₁.1 := by have v := congrArg Prod.fst a'.thin;exact v
theorem depth : a₀.2.1 = a₁.2.1 := congrArg (fun p => p.2.1) a'.thin
theorem cell (i) : thinFrame (a₀.2.2 i) = thinFrame (a₁.2.2 i) :=
  congrArg (fun p => p.2.2 i) a'.thin
theorem head : (Pile.top a₀).2.1 = (Pile.top a₁).2.1 := by
  rw [Pile.top,Pile.top,a'.depth]
  exact congrArg (fun p => p.2.1) (a'.cell _)
theorem value : (Pile.top a₀).2.2.1 = (Pile.top a₁).2.2.1 := by
  rw [Pile.top,Pile.top,a'.depth]
  exact congrArg (fun p => p.2.2.1) (a'.cell _)
theorem top (h : d < a₀.2.1) : Pile.top a₀ = Pile.top a₁ := by
  rw [Pile.top,Pile.top,a'.live _ (by omega) (by omega),a'.depth]
theorem resize (l : ℕ) : Shade d (Pile.resize a₀ l) (Pile.resize a₁ l) :=
  ⟨Prod.ext rfl (by have v := congrArg Prod.snd a'.thin;exact v),a'.live⟩
theorem pop : Shade (min d (a₀.2.1-1)) (Pile.pop a₀) (Pile.pop a₁) := by
  constructor
  · refine Prod.ext ?_ (Prod.ext (congrArg (· - 1) a'.depth) (congrArg (fun p => p.2.2) a'.thin))
    change (Pile.top a₀).1 = (Pile.top a₁).1
    rw [Pile.top,Pile.top,a'.depth]
    have p := congrArg Prod.fst (a'.cell (a₁.2.1 - 1));exact p
  intro i u t
  change i < a₀.2.1 - 1 at t
  exact a'.live _ (by omega) (by omega)
theorem accum (i j : ℕ) (u : F) : Pile.accumulate a₀ i j u = Pile.accumulate a₁ i j u := by
  have p (n) (g : Pile F) : Pile.prefixAt (thinPile g) n = Pile.prefixAt g n := rfl
  rw [Pile.accumulate,Pile.accumulate,a'.length,a'.depth,← p _ a₀,a'.thin,p]
theorem push (k j : ℕ) (u : F) (X : Front.Data F) (i : ℕ) :
    Shade d (Pile.add a₀ k j u X i) (Pile.add a₁ k j u X i) := by
  refine ⟨by rw [← thin_add,← thin_add,a'.thin],?_⟩
  intro l e h
  change l < a₀.2.1+1 at h
  simp only [Pile.add,store,a'.accum,a'.length,← a'.depth]
  split
  · rfl
  exact a'.live _ e (by omega)

end Shade


end NR15.Frost
