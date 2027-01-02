import NR15.Crown.Born

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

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

def Bright (a : Deck F n) (π : Fin n → ℤ) (χ : Fin n → Bool) (m : Fin n → ℕ) :=
  ∀ i d, d < m i → EqualAt a π χ i d

namespace Join
variable (y₀ : Join r₀ π ρ χ)
include y₀

theorem trace (v : d < high r₀.left i) (e₀ : d+r₀.rise i = t+r₀.fall i) :
    base r₀.right ρ t i = base r₀.left π d i ∧
    coeff r₀.right t i = coeff r₀.left d i := by
  have u := (preserved y₀.both y₀.cells v e₀).2.2
  simp only [base,cached,Ridge.coeff,y₀.fixed i (Nat.zero_lt_of_lt v),u,and_self]

theorem inheritAt (v : d < high r₀.left i) (p : d < high r₀.left (tip r₀.left d i))
    (e₀ : d+r₀.rise i = t+r₀.fall i) (h₀ : EqualAt r₀.left π χ i d) :
    EqualAt r₀.right ρ χ i t := by
  have l := (y₀.both.zone_eq v.le e₀).2.2
  obtain ⟨u,w⟩ := y₀.both.same v.le (y₀.both.up.base.member v.le)
  have t₀ := y₀.trace v e₀
  have t₁ := y₀.trace (t:=t) p (by rw [u,w,e₀])
  unfold EqualAt
  rw [← l,t₀.1,t₀.2,t₁.1]
  exact h₀

theorem step (h₁ : Trail r₀.left a L₁)
    (w₁ : Bright r₀.left π χ (width r₀.left a L₁)) :
    Bright r₀.right ρ χ (width r₀.right a (r₀.rev :: L₁)) := by
  intro i t v
  erw [Trail.step (r₀:=r₀.rev) y₀.both.reverse i h₁] at v
  change t < width r₀.left a L₁ i + r₀.rise i - r₀.fall i at v
  by_cases e₀ : t + r₀.fall i < r₀.rise i
  · have m := y₀.both.up.one i
    rw [show t = 0 by omega]
    exact y₀.born i (by omega)
  let d := t+r₀.fall i-r₀.rise i
  have u : d < width r₀.left a L₁ i := by unfold d;omega
  have l := u.trans_le (h₁.short i)
  have g := h₁.closed.full i d u _ (h₁.left.member l.le)
  exact y₀.inheritAt l (g.trans_le (h₁.short _)) (by unfold d; omega) (w₁ i d u)
end Join


end NR15.Crown
