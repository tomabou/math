import NR15.Root.Machine
import NR15.Root.Deletion

/-! Any used slot of a regular later choice occurs already on a successful pair of singletons. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Skew NR53.Wedge Finset Matrix Binary
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {i : J} {k : I} {X : Finset J} {Z : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}

variable {rank : ∀ i,Y i → ℕ} {B : Matrix (Axis I Y) (Axis I Y) F}
  {χ : Axis I Y → Bool}
open Slots Schur

def subset (a b : ∀ i,Y i) (X : Finset J) (i : J) :=
  if i ∈ X then b i else a i

theorem same (h : X ⊆ changes a b) : changes a (subset a b X) = X := by
  ext i
  by_cases e : i ∈ X
  · simp [subset,e,mem_changes.mp (h e)]
  simp [subset,e]

theorem mono (h : Weak rank a b) : Weak rank a (subset a b X) := by
  intro i
  by_cases e : i ∈ X
  · simpa [subset,e] using h i
  simp [subset,e,above]

theorem smaller (h : X ⊆ changes a b) :
    next o a (subset a b X) Z =
    Binary.packet (stepPair I o a b) (unit Y) X Z := by
  rw [next,same h]
  ext k
  rw [mem_packet,mem_packet]
  apply or_congr_left
  constructor
  all_goals
    rintro ⟨j,e,d,t⟩
    cases d
    · exact ⟨j,e,false,t⟩
    exact ⟨j,e,true,by simpa [stepPair,tip,subset,e] using t⟩

def NoCycle (B : Matrix (Axis I Y) (Axis I Y) F)
    (rank : ∀ i,Y i → ℕ) (o a : ∀ i,Y i) :=
  ∀ b, Weak rank a b → Nonsingular B (next o a b ∅) → b = a

theorem project (alt : Alt B) (gr : Graded B χ Bool.not) (no : NoCycle B rank o a)
    (rise : Weak rank a b) (hit : Nonsingular B (next o a b Z)) (ne : a i ≠ b i) :
    ∃ c, Weak rank a c ∧ c i = b i ∧ (∀ j, c j = a j ∨ c j = b j) ∧
      ∃ Z' ⊆ Z, Z'.card = 2 ∧ Nonsingular B (next o a c Z') := by
  have p (X) (s : X ⊆ changes a b)
      (t : Nonsingular B (Binary.packet (stepPair I o a b) (unit Y) X ∅)) : X = ∅ := by
    rw [← smaller s] at t
    have v := no _ (mono rise) t
    rw [← same s,v]
    ext j; simp
  obtain ⟨X,s,Z',sub,t,e,k⟩ := project_pair alt gr step_injective hit p (mem_changes.mpr ne)
  refine ⟨_,mono (X:=X) rise,by simp [subset,e],?_,_,sub,t,by rw [smaller s];exact k⟩
  intro j
  unfold subset
  split <;> simp

end NR15.Root.Board
