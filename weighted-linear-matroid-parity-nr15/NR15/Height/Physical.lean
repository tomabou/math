import NR15.Height.Count

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

def Feasible (K : Matrix I I F) (X : List I) := X.Nodup ∧ Regular (corner K X)

theorem reading (e : Built b₀ α π p s P B)
    (m : physical (forestForm H B) = K) (X : List I) :
    vac (H.C (raw B X)) ≠ 0 ↔ Feasible K X := by
  by_cases h : X.Nodup
  · rw [vacuum H e.operator e.confined.one h,m,Feasible,and_iff_right h]
  have k := repeat_zero F (X:=X.reverse) (by simpa using h)
  simp [raw,k,Feasible,h]

theorem outside (e : Built b₀ α π p s P B)
    (m : physical (forestForm H B) = K) (z : Away α Z) (X : List I) :
    observe H Z (raw B X) ≠ 0 ↔ Feasible K (X++Z) := by
  rw [observed z e.confined]
  exact reading e m _

structure Witness (α : Structure I) (K : Matrix I I F) (ρ : I → ℤ) (X Z : List I) : Prop where
  nonnegative : ∀ Y, Pick α Y → Feasible K Y → 0 ≤ weight ρ Y
  live : Feasible K (X++Z)
  unique : ∀ Y, Below α ρ X Y → ¬ Feasible K (Y++Z)

theorem physical_count (e : Kept κ.Known b₀ m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (a : Pick α X) (g : Chosen κ cut α X) (b : Blank α H) (h : Legal p s H)
    (f : physical (forestForm H B) = K) (w : Witness α K ρ X Z)
    (z : Away α Z) (t : Even Z.length) :
    score (beginAt κ) cut α m none ≤ 5*(weight π X + weight p Z) + excess X + 8 := by
  have u := e.clean.built
  have d : Safe α B H ρ := fun Y c l =>
    not_ne_iff.mp (fun v => l.not_ge (w.nonnegative _ c ((reading u f _).mp v)))
  exact count e o a g b d h
    ⟨(outside u f z _).mpr w.live,fun Y r =>
      not_ne_iff.mp (fun v => w.unique _ r ((outside u f z _).mp v))⟩ t


end NR15.Height
