import NR15.Root.VaultSeed
import NR15.Root.JourneyFinish

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

def Current (rank : ∀ i, Y i → ℕ) (o a : ∀ i, Y i) (W : Finset I) : Axis I Y → Prop
  | .inl (.inl (.inl i)) => i ∈ W
  | .inl (.inl (.inr i)) => o i = a i
  | .inl (.inr ⟨i,y⟩) => rank i (a i) < rank i y
  | .inr ⟨i,y⟩ => o i ≠ a i ∧ y = a i

def Later (rank : ∀ i, Y i → ℕ) (a : ∀ i, Y i) : Axis I Y → Prop
  | .inr ⟨i,y⟩ => rank i (a i) < rank i y
  | _ => False

open scoped Classical in
def world (rank : ∀ i, Y i → ℕ) (o a : ∀ i, Y i) (W : Finset I) :=
  univ.filter (Current rank o a W)
open scoped Classical in
def stock (rank : ∀ i, Y i → ℕ) (o a : ∀ i, Y i) (W : Finset I) :=
  univ.filter fun x => Current rank o a W x ∨ Later rank a x

@[simp] theorem in_world : x ∈ world rank o a W ↔ Current rank o a W x := by
  simp [world]
@[simp] theorem in_stock : x ∈ stock rank o a W ↔ Current rank o a W x ∨ Later rank a x := by
  simp [stock]

theorem world_sub : world rank o a W ⊆ stock rank o a W :=
  fun _ u => in_stock.mpr (.inl (in_world.mp u))

@[simp] theorem at_unit : unit Y k ∈ stock rank o a W ↔ k ∈ W := by
  simp [Current,Later,unit]

@[simp] theorem at_pivot : pivot I o a i ∈ world rank o a W := by
  simp only [pivot,in_world]
  split <;> simp_all [Current,hub,plug]

@[simp] theorem at_tip :
    tip I b i ∈ stock rank o a W ↔ rank i (a i) < rank i (b i) := by
  simp [Current,Later,tip]

theorem realm_world (g : Realm rank o a S h) : S ⊆ world rank o a W := by
  intro x hx
  obtain ⟨i,b,t,_,_,rfl|rfl⟩ := g.form x hx
  · exact at_pivot
  exact in_world.mpr t

theorem world_units : namesOf Y W ⊆ world rank o a W := by
  intro x hx
  obtain ⟨k,p,rfl⟩ := mem_image.mp hx
  exact in_world.mpr p

theorem in_next (r : Slots.Weak rank a b) (s : Z ⊆ W) :
    next o a b Z ⊆ world rank o a W := by
  intro x m
  rcases mem_next.mp m with ⟨i,p,rfl|rfl⟩|⟨k,p,rfl⟩
  · exact at_pivot
  · exact in_world.mpr ((r i).resolve_left (Ne.symm p))
  exact in_world.mpr (s p)

end NR15.Root.Board
