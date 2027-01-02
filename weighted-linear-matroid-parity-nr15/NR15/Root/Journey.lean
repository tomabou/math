import NR15.Root.RealmPassage

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}

structure Gain (M : Matrix (Plain I Y) (Plain I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a b : ∀ i,Y i) (U Z : Finset I) : Prop where
  rise : Slots.Weak rank a b
  found : Nonsingular (remaining M o a U) (next o a b Z)
  top : ∀ c, Slots.Weak rank b c →
    Nonsingular (remaining M o a U) (next o a c Z) → c = b

inductive Journey (M : Matrix (Plain I Y) (Plain I Y) F)
    (rank : ∀ i, Y i → ℕ) (o : ∀ i,Y i) (W : Finset I) :
    Finset I → (∀ i,Y i) → ℕ → Prop
  | start : Journey M rank o W ∅ o 0
  | step {U Z : Finset I} {a b : ∀ i,Y i} {l : ℕ}
      (prev : Journey M rank o W U a l) (available : Z ⊆ W \ U) (two : Z.card = 2)
      (move : Gain M rank o a b U Z) : Journey M rank o W (U ∪ Z) b (l+1)

variable {l : ℕ}
variable (w : Journey M rank o W U a l)
include w

theorem Journey.inside : U ⊆ W := by
  induction w with
  | start => exact empty_subset _
  | step _ a _ _ ih => exact union_subset ih (a.trans sdiff_subset)

theorem Journey.count : U.card = 2*l := by
  induction w with
  | start => simp
  | step _ a t _ ih =>
    have d := disjoint_left.mpr (fun _ u v => (mem_sdiff.mp (a v)).2 u)
    rw [card_union_of_disjoint d,t,ih,mul_add,mul_one]

theorem Journey.rise : Slots.Weak rank o a := by
  induction w with
  | start => exact .refl
  | step _ _ _ y ih => exact ih.trans y.rise

theorem Journey.regular (g : Slots.First rank o) : Nonsingular (augmented M) (used o a U) := by
  induction w with
  | start =>
    have z : used o o (∅ : Finset I) = ∅ := by ext; simp [used,mem_next]
    rw [z]
    intro x u _
    exact funext fun i => u _ (notMem_empty _)
  | step _ a _ y ih =>
    have d := disjoint_left.mpr (fun _ u v => (mem_sdiff.mp (a v)).2 u)
    exact (advance (g.keep y.rise) d ih).mp y.found

theorem Journey.no_cycle (g : Slots.First rank o)
    (p : NoCycle (remaining M o o ∅) rank o o) :
    NoCycle (remaining M o a U) rank o a := by
  cases w with
  | start => exact p
  | step prev a _ y =>
    intro c t m
    have d := disjoint_left.mpr (fun _ u v => (mem_sdiff.mp (a v)).2 u)
    have z := (nested g y.rise (prev.regular g) y.found d (disjoint_empty_right _) t).mp m
    rw [union_empty] at z
    exact y.top _ t z

end NR15.Root.Board
