import NR15.Frost.Guard
import NR15.Frost.Screen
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
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}

open NR15.Loom

theorem Guard.next (a : Guard z z' c₀) (e : Dawn.Justified z)
    (s : Tide.Safe (hopBack z).1.1.1.1 f)
    (t : (Tide.price (hopBack z) f : ℝ) ≤ t₀) :
    let k := (Front.climb z',c₀)
    Guard (hopBack z) (copy (renewed k)) (renew k) ∧
      Tide.Costs (restoreAll k.1).1 f t₀ ∧
      rare (page (Loom.profile k.1) f) (retrieve (renewed k)) := by
  obtain ⟨n,U,H,h₀,h₁,B,A,P,⟨w⟩⟩ := e
  have h : (Repair.printed z).1.1 = n := w.mid.data.length
  have d := (ascent w).push (a.layered _ h)
  have m := a.pair.climb_same
  have eq : renew (Front.climb z,c₀) = renew (Front.climb z',c₀) := m.update
  have y := front w d m
  have l := read_clear w d m s t
  have k := (descent w).pop d (operate w d)
  refine ⟨⟨⟨y.symm,?_⟩,?_⟩,l⟩
  · intro i
    rw [← eq]
    exact m.popped (v:=c₀.2) i
  intro o b
  have u : o = n := b.symm.trans w.next.root.data.length
  rw [u]
  rw [← eq]
  exact k


end NR15.Frost
