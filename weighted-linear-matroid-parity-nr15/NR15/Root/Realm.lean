import NR15.Root.FieldFlag
import NR15.Root.NoCycle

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

def priority (I : Type) (rank : ∀ i, Y i → ℕ) : Axis I Y → ℕ
  | .inl (.inr ⟨i,y⟩) => rank i y
  | _ => 0

def convert (I : Type) (Y : J → Type) : Axis I Y → Axis I Y
  | .inl (.inr u) => .inr u
  | x => x

def namesOf (Y : J → Type) [∀ i, DecidableEq (Y i)] (W : Finset I) := W.image (unit Y)

def extra (I : Type) [DecidableEq I] (o a b : ∀ i, Y i) :=
  next o a b (∅ : Finset I)

@[simp] theorem priority_tip :
    priority I rank (tip I a i) = rank i (a i) := rfl
@[simp] theorem priority_pivot :
    priority I rank (pivot I o a i) = 0 := by
  rw [pivot]
  split <;> rfl

@[simp] theorem tip_pivot : tip I c i ≠ pivot I o a j := by
  rw [pivot]; split <;> simp [hub,tip,plug]
@[simp] theorem pivot_tip : pivot I o a j ≠ tip I c i := tip_pivot.symm

@[simp] theorem pivot_eq : pivot I o a i = pivot I o a j ↔ i = j := by
  refine ⟨fun t => ?_,by rintro rfl; rfl⟩
  unfold pivot at t
  split_ifs at t
  · simpa only [hub,Sum.inl.injEq,Sum.inr.injEq] using t
  exact (plug_eq.mp t).1

@[simp] theorem mem_extra :
    x ∈ extra I o a b ↔ ∃ i, a i ≠ b i ∧ (x = pivot I o a i ∨ x = tip I b i) := by
  simp [extra,mem_next]

theorem next_eq : next o a b Z = extra I o a b ∪ namesOf Y Z := by
  ext x
  rw [mem_next,mem_union,mem_extra,namesOf,mem_image]
  simp only [eq_comm]

theorem names_inj (Y : J → Type) : Function.Injective (unit (I:=I) Y) := by
  intro i j h
  simpa [unit] using h

@[simp] theorem names_card : (namesOf Y Z).card = Z.card :=
  card_image_of_injective _ (names_inj _)

theorem extra_eq : extra I o a b = extra I o a c → b = c := by
  intro e
  funext i
  have s := congrArg (fun X => tip I b i ∈ X) e
  have t := congrArg (fun X => tip I c i ∈ X) e
  simp only [extra,next_tip] at s t
  by_cases g : a i = b i <;> by_cases h : a i = c i <;> grind

end NR15.Root.Board
