import NR15.Bank.Solo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bank

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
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

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
open NR15.Crown NR15.Handoff
variable {S E : Set (Fin n)} {g g' : Fin n → Fin n}
  {ξ η : ℕ → Fin n → F} {m₀ : Mem ℕ}


def Same (g : Fin n → Fin n) (δ : Fin n → ℕ) := ∀ i j, g i = g j → δ i = δ j
def Signals (D : Matrix (Fin n) (Fin n) F) (ξ : ℕ → Fin n → F) :=
  fun k => D *ᵥ ξ k

def Reads (δ : Fin n → ℕ) (ξ : ℕ → Fin n → F)
    (D : Matrix (Fin n) (Fin n) F) (η : ℕ → Fin n → F) :=
  ∀ k i, k < δ i → η k i = Signals D ξ k i

structure Add (r : Middle.Layer F n) (δ μ : Fin n → ℕ) (o : ℕ)
    (ξ η : ℕ → Fin n → F) : Prop where
  same : Same r.top δ
  slot : ∀ i ∈ area r, δ i = o
  next : ∀ i, μ i = if i ∈ area r then δ i + 1 else δ i
  old : ∀ k i, k < δ i → η k i = Signals r.change ξ k i
  new : ∀ i ∈ area r, η o i = r.source i

theorem lift_read {v₀ v₁ : Fin n → F} {D : Matrix (Fin n) (Fin n) F}
    (p₀ : Internal g D) (e : ∀ j, g i = g j → v₀ j = v₁ j) :
    (D *ᵥ v₀) i = (D *ᵥ v₁) i := by
  simp only [mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases l : D i j = 0
  · simp [l]
  rw [e j (p₀ i j l)]

namespace Add
variable (w₀ : Add r δ μ o ξ η)
include w₀

theorem at_slot (h₀ : i ∈ area r) : μ i = o+1 :=
  (w₀.next i).trans (by rw [ite_eq_left h₀,w₀.slot i h₀])

theorem step : Same r.child μ := by
  intro i j k
  rw [w₀.next,w₀.next,w₀.same i j (r.sub i j k),propext (area_child r i j k)]

theorem grow (i : Fin n) : δ i ≤ μ i := by rw [w₀.next];split <;> omega

end Add


end NR15.Bank
