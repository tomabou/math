import NR15.Height.Quiet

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

/-- A strictly smaller physical input using whole pairs. Costs here
are taken *before* increases to the marked pairs. -/
structure Below (α : Structure I) (ρ : I → ℤ) (X Y : List I) : Prop where
  pick : Pick α Y
  sub : ∀ i ∈ Y, i ∈ X
  shorter : Y.length < X.length
  cheap : weight ρ Y ≤ weight ρ X

theorem Below.left (a : Below α ρ X Z) (b : Pick β Y) :
    Below (.merge α β) ρ (X++Y) (Z++Y) where
  pick := .both a.pick b
  sub i h := List.mem_append.mpr ((List.mem_append.mp h).imp_left (a.sub i))
  shorter := by simpa using a.shorter
  cheap := by simpa only [BlockStep.append_cost,add_le_add_iff_right] using a.cheap

theorem Below.right (a : Pick α X) (b : Below β ρ Y Z) :
    Below (.merge α β) ρ (X++Y) (X++Z) where
  pick := .both a b.pick
  sub i h := List.mem_append.mpr ((List.mem_append.mp h).imp_right (b.sub i))
  shorter := by simpa using b.shorter
  cheap := by simpa only [BlockStep.append_cost,add_le_add_iff_left] using b.cheap

theorem Below.both {R : List I} (a : Below α ρ X Z) (b : Below β ρ Y R) :
    Below (.merge α β) ρ (X++Y) (Z++R) where
  pick := .both a.pick b.pick
  sub i h := List.mem_append.mpr ((List.mem_append.mp h).imp (a.sub i) (b.sub i))
  shorter := by rw [List.length_append,List.length_append]; exact Nat.add_lt_add a.shorter b.shorter
  cheap := by rw [BlockStep.append_cost,BlockStep.append_cost]; exact add_le_add a.cheap b.cheap

theorem Below.up (a : Below α ρ X Y) (l : ℤ) : Below (.stretchBy l α) ρ X Y :=
  ⟨.high a.pick,a.sub,a.shorter,a.cheap⟩

theorem below_empty (a : X ≠ []) (e : 0 ≤ weight ρ X) (α : Structure I) :
    Below α ρ X [] :=
  ⟨no_pick α,by simp, List.length_pos_iff.mpr a, e⟩

def Exact (α : Structure I) (B : Op) (ρ : I → ℤ) (X : List I) (x : D) :=
  ∀ f : D →ₗ[F] F, (∀ Y, Below α ρ X Y → f (raw B Y) = 0) → f x = f (raw B X)

theorem identical (α : Structure I) (B : Op) (ρ : I → ℤ) (X : List I) :
    Exact α B ρ X (raw B X) := fun _ _ => rfl


end NR15.Height
