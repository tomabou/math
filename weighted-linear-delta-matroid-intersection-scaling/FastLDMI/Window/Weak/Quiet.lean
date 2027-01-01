import FastLDMI.Window.Weak.Shift

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

theorem idle_eq (a : Idle g t i) (b : g i = g j) : Idle g t j :=
  fun k r u => a k r (u.trans b.symm)

theorem via {m₀ : V → V} (q : LocalTo g A) (u : ∀ i, m₀ (g i) = m₀ i) :
    LocalTo m₀ A := by
  intro i j h
  rw [← u i,q h,u j]

theorem same_row (q : LocalTo g X) (p : ∀ i, Idle g t i → ¬R i) (u : Tier.Trial.Confined R A)
    (z : Idle g t i) (j : V) : (Aᵀ*X*A) i j = X i j := by
  have a : ∀ j, (Aᵀ*X) i j = X i j := by
    intro j
    simp only [Matrix.mul_apply,transpose_apply,u.column (p i z)]
    simp [Matrix.one_apply]
  rw [Matrix.mul_apply]
  simp only [a]
  calc
    _ = (X*(1:Matrix V V K)) i j := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      by_cases h : X i k = 0
      · simp [h]
      have y : A k j = (1 : Matrix V V K) k j := by
        by_contra e
        exact p k (idle_eq z (q h)) (u _ _ e).1
      rw [y]
    _ = _ := by rw [Matrix.mul_one]

theorem target (w : Canopy.Reshape P Y R x y A) :
    Canopy.Reshape P Y (fun i => R i ∧ P.mate i ≠ i) x y A := by
  induction w with
  | same p => exact .same p
  | edge a _ b v r ih =>
    obtain ⟨M,N,h,-⟩ := a.valid
    exact .edge a ih b v (fun i u => ⟨r i u,h.ordinary i u⟩)

theorem Place.closed (e : Place x g) (k : ∀ i, i ∈ F ↔ ¬Idle g t i) :
    Tier.Sectional.Closed x.m (· ∈ F) := by
  intro i j h
  have u : g i = g j := by rw [← e.root i,h,e.root]
  dsimp only
  rw [k,k]
  exact not_congr ⟨fun q => idle_eq q u, fun q => idle_eq q u.symm⟩

end Weak

end
end FastLDMI.Gliding
