import FastLDMI.Window.Dock.Credit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Dock
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T V W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq W]
  {B : Numeric.Tree T W} {D : MatrixD V W} {w : W}
  {Q : Arbor.Input V K} {P : Book V K} {Y : Bin V K}
  {s t : Finset V} {x y z : Store V K} {M H : Polar.Change V K}
  {X A L : Matrix V V K} {v : Axis V} {i j k : V}
  {u l c θ : ℤ} {n d N κ : ℕ} {R : V → Prop}
  {F : Decision V K} {β : MM.Bank} {ε γ : ℝ}

variable [DecidableEq T] {a b : W → ℕ} {r p : ℕ}

open Recode
variable {C : V → Prop} {Y₀ : Matrix V V K}

theorem shared (q : B.Legal (a + wait w r)) (s : B.Shape) {i₀ j₀}
    (b : place B D (wait w r) i = place B D (wait w r) i₀)
    (t₀ : place B D (wait w r) j = place B D (wait w r) j₀) :
    toll B D (a+wait w r) i j = toll B D (a+wait w r) i₀ j₀ := by
  rw [add_comm] at q ⊢
  unfold toll
  exact congrArg₂ _ (same_place s q b) (same_place s q t₀)

structure Run (B : Numeric.Tree T W) (D : MatrixD V W) (w : W) (C : V → Prop)
    (x y : Store V K) (r : ℕ) (A : Matrix V V K) : Prop where
  fixed : ∀ i, C i → place B D (wait w r) (y.m i) = place B D (wait w r) i
  price : ∀ i j, C i → C j → y.B i j ≠ 0 → toll B D (wait w r) i j ≤ y.q i + y.q j
  pull : ∀ i j, C i → C j → A⁻¹ i j ≠ 0 →
    place B D (wait w r) i = place B D (wait w r) j ∧ x.q i ≤ y.q j + (r - D i w : ℕ)

structure Scene (B : Numeric.Tree T W) (D : MatrixD V W) (w : W) (C : V → Prop)
    (a : W → ℕ) (r : ℕ) : Prop where
  shape : B.Shape
  label : ∀ i, Label B (D i)
  legal : B.Legal (a + wait w r)
  zero : a w = 0
  loc : w ∈ B.verts
  radius : ∀ i, ¬ C i → r ≤ D i w

theorem Scene.both (u₀ : Scene B D w C a r) (v : ¬(C i ↔ C j)) :
    toll B D (a+wait w r) i j + (r - D i w : ℕ) + (r - D j w : ℕ) ≤ toll B D a i j := by
  by_cases p : C j
  · have h₀ := u₀.radius i fun t => v (iff_of_true t p)
    rw [Nat.sub_eq_zero_of_le h₀,Nat.cast_zero,add_zero,toll_symm i j,toll_symm (a:=a) i j]
    exact credit_after u₀.shape u₀.loc u₀.label u₀.legal u₀.zero h₀
  have h₀ := u₀.radius j p
  rw [Nat.sub_eq_zero_of_le h₀,Nat.cast_zero,add_zero]
  exact credit_after u₀.shape u₀.loc u₀.label u₀.legal u₀.zero h₀

theorem Run.back (p : Run B D w C x y r A)
    (g : Tier.Trial.Confined C A) (m : IsUnit A.det) (k : Welded C x y z A) :
    Back B D w x z r A := by
  intro i j t
  have f₁ := Tier.Sectional.confined_inv g m
  by_cases q₀ : C j
  · have q₁ := (Tier.Sectional.confined_split f₁ t).mpr q₀
    obtain ⟨b,h⟩ := p.pull i j q₁ q₀ t
    rw [(k.inside j q₀).2.1]
    exact ⟨b,h⟩
  have c₁ : i = j := by
    by_contra h
    rw [f₁.column q₀ i,Matrix.one_apply,if_neg h] at t;contradiction
  subst i
  exact ⟨rfl,by rw [(k.outside _ q₀).2.1];simp⟩

end Dock

end
end FastLDMI.Gliding
