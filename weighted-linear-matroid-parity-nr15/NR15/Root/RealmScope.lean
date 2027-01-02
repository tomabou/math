import NR15.Root.Realm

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

structure Realm (rank : ∀ i, Y i → ℕ) (o a : ∀ i, Y i) (S : Finset (Axis I Y))
    (h : Axis I Y → Axis I Y) : Prop where
  idem : ∀ i, h (h i) = h i
  all : AllOrNone h S
  ranked : Ranked h (priority I rank)
  form : ∀ x ∈ S, ∃ i, ∃ (b : ∀ i, Y i), rank i (a i) < rank i (b i) ∧ tip I b i ∈ S ∧
    h x = pivot I o a i ∧ (x = pivot I o a i ∨ x = tip I b i)

def basis (I : Type) (o a : ∀ i, Y i) : Axis I Y → Axis I Y
  | .inl (.inr ⟨i,_⟩) => pivot I o a i
  | x => x

def assign (o a : ∀ i, Y i) (Q : Finset (Axis I Y)) (x : Axis I Y) :=
  if x ∈ Q then basis I o a x else x

def scope (o a : ∀ i, Y i) (Q : Finset (Axis I Y)) := Q ∪ Q.image (basis I o a)

def Suitable (rank : ∀ i, Y i → ℕ) (a : ∀ i,Y i) (Q : Finset (Axis I Y)) :=
  ∀ x ∈ Q, ∃ (b : ∀ i, Y i), ∃ i, x = tip I b i ∧ rank i (a i) < rank i (b i)

theorem Suitable.off (s : Suitable rank a Q) (o c : ∀ i, Y i) (i : J) :
    pivot I o c i ∉ Q := by
  intro m
  obtain ⟨_,_,v,_⟩ := s _ m
  exact pivot_tip v

theorem Suitable.realm (s : Suitable rank a Q) (o : ∀ i, Y i) :
    Realm rank o a (scope o a Q) (assign o a Q) := by
  have r (i) : assign o a Q (pivot I o a i) = pivot I o a i := ite_eq_right (s.off o a i)
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    by_cases m : x ∈ Q
    · obtain ⟨b,i,rfl,_⟩ := s _ m
      rw [show assign o a Q (tip I b i) = pivot I o a i from ite_eq_left m,r]
    rw [show assign o a Q x = x from ite_eq_right m]
    exact ite_eq_right m
  · have p : ∀ x ∈ scope o a Q, assign o a Q x ∈ scope o a Q := by
      intro x m
      rw [assign]
      split
      next t => exact mem_union_right _ (mem_image_of_mem _ t)
      exact m
    intro x m y e
    by_cases c : y ∈ Q
    · exact mem_union_left _ c
    rw [← show assign o a Q y = y from ite_eq_right c,e]
    exact p _ m
  · intro x
    by_cases m : x ∈ Q
    · obtain ⟨b,i,rfl,_⟩ := s _ m
      rw [show assign o a Q (tip I b i) = pivot I o a i from ite_eq_left m,priority_pivot]
      exact Nat.zero_le _
    exact le_of_eq (congrArg _ (ite_eq_right m))
  intro x m
  rcases mem_union.mp m with t|t
  · obtain ⟨b,i,rfl,d⟩ := s _ t
    exact ⟨i,b,d,m,ite_eq_left t,.inr rfl⟩
  obtain ⟨k,v,rfl⟩ := mem_image.mp t
  obtain ⟨b,i,rfl,d⟩ := s _ v
  exact ⟨i,b,d,mem_union_left _ v,r i,.inl rfl⟩

end NR15.Root.Board
