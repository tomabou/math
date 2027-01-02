import NR15.Root.RealmMorph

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

/-- Every admissible future pivot, regardless of the number of singletons it uses,
has all of its stars in the retained part. -/
def Within (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a : ∀ i, Y i) (W : Finset I) (S : Finset (Axis I Y)) :=
  ∀ b, Slots.Weak rank a b → ∀ Z ⊆ W, Nonsingular K (next o a b Z) → extra I o a b ⊆ S

def pair (x y : Axis I Y) (b : Bool) := if b then x else y

def Uses (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a : ∀ i, Y i) (W : Finset I) (x : Axis I Y) :=
  ∃ b, Slots.Weak rank a b ∧ x ∈ extra I o a b ∧
    ∃ Z ⊆ W, Nonsingular K (next o a b Z)

structure Terminal (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a : ∀ i, Y i) (S D : Finset (Axis I Y)) (h : Axis I Y → Axis I Y)
    (W : Finset I) (R V : Finset ℕ) (e : ℕ → Hall.Role (Axis I Y) F) (i : J) : Prop where
  realm : Realm rank o a (S ∪ D) h
  span : Within K rank o a W (S ∪ D)
  no : NoCycle K rank o a
  color : ∃ χ, Graded K χ Bool.not
  last : UnitStar h (pivot I o a i) D
  split : Disjoint S D
  file : Hall.File K h (priority I rank) S (namesOf Y W) R V e
  free : ∀ j ∈ V, ∀ x, Hollow.Unseen (Hall.domain e j) (Hall.weight e j) x →
    ∀ l ∈ D, (K *ᵥ x) l = 0

theorem pair_set : univ.image (pair x y) = {x,y} := by
  ext z
  simp [pair,eq_comm]

theorem pair_injective (d : x ≠ y) : Function.Injective (pair x y) := by
  intro b c e
  cases b <;> cases c <;> simp [pair,d,d.symm] at e ⊢


variable (w : Terminal K rank o a S D h W R V e i)
include w

theorem Terminal.yard : Yard K h (S ∪ D) := w.realm.yard w.file.yard.form w.no

theorem Terminal.block : AllOrNone h D := by
  intro x m y z
  exact (w.last.2 _).mpr (z.trans ((w.last.2 _).mp m))

theorem Terminal.trial (p : x ∈ D) (n : x ≠ pivot I o a i) :
    Hall.Trial K h (priority I rank) S (namesOf Y W) R V e (pair (pivot I o a i) x) := by
  have q : ∀ b, pair (pivot I o a i) x b ∈ D := by
    intro b
    cases b
    · exact p
    exact w.last.mem
  refine ⟨w.file,pair_injective n.symm,?_,?_,fun _ m b _ z => w.free _ m _ z _ (q b)⟩
  · intro b m
    rcases mem_union.mp m with t|t
    · exact disjoint_left.mp w.split t (q b)
    exact disjoint_left.mp w.realm.disjoint (mem_union_right _ (q b)) t
  have g := w.yard.pin (mem_union_right S p)
  rw [(w.last.2 _).mp p] at g
  intro b c
  cases b <;> cases c <;> first | exact w.yard.form.diagonal _ | exact g |
    exact (w.yard.form.entry _ _).trans (by simp [pair,g])

end NR15.Root.Board
