import NR15.Root.Schedule
import NR15.DP.Leaders

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

/-- Source zero is fixed. Source one is the placeholder row. -/
def normal (X : Finset ℕ) := insert 0 X
def shell (X : Finset ℕ) := insert 1 (normal X)
def pulse (F : Type) [Field F] : Col F := Pi.single 1 1

structure Scene (R V X Y : Finset ℕ) (A : Columns F) : Prop where
  open_ : DP.Open R V A
  zero : 0 ∉ V
  one : 1 ∉ V
  all : R = shell V
  part : V = X ∪ Y
  disj : Disjoint X Y
  seen : ∀ i ∈ X, Present (normal X) (A i)
  lone : ∀ i ∈ Y, ∀ j ∈ R, j ≠ 1 → A i j = 0

variable (s : Scene R V X Y A)
include s

theorem Scene.left : X ⊆ V := s.part.symm ▸ subset_union_left
theorem Scene.right : Y ⊆ V := s.part.symm ▸ subset_union_right
theorem Scene.first : (0:ℕ) ∈ R := by rw [s.all]; simp [shell,normal]
theorem Scene.second : (1:ℕ) ∈ R := by rw [s.all]; simp [shell]
theorem Scene.lt (m : i ∈ V) : 1 < i := s.open_.first _ s.second s.one _ m

theorem Scene.normal_sub : normal X ⊆ R :=
  insert_subset s.first (s.left.trans s.open_.sub)
theorem Scene.sub : shell X ⊆ R := insert_subset s.second s.normal_sub

theorem Scene.without : R \ Y = shell X := by
  ext i
  have u := s.left
  have v := s.right
  have d := disjoint_left.mp s.disj
  have q := s.zero
  have t := s.one
  rw [s.all,s.part]
  simp only [mem_sdiff,shell,normal,mem_insert,mem_union]
  grind

theorem Scene.inter (h : i ∈ shell X) (t : i ∈ V) : i ∈ X := by
  simp only [shell,normal,mem_insert] at h
  exact (h.resolve_left (fun e => s.one (e ▸ t))).resolve_left (fun e => s.zero (e ▸ t))

theorem Scene.visible (h : Present (normal X) a) : Present R a :=
  h.imp fun _ t => ⟨s.normal_sub t.1,t.2⟩

theorem Scene.region (m : i ∈ R) (n : i ∉ Y) (t : i ≠ 1) : i ∈ normal X := by
  have h : i ∈ R \ Y := mem_sdiff.mpr ⟨m,n⟩
  rw [s.without] at h
  exact (mem_insert.mp h).resolve_left t

theorem Scene.line (z : Vanish (normal X) a) : Line R Y (pulse F) a (a 1) := by
  intro i m n
  by_cases t : i = 1
  · subst i; simp [pulse]
  simp [pulse,t,z _ (s.region m n t)]

theorem Scene.bound : Bound R Y A (pulse F) (fun j => A j 1) := by
  intro i m
  refine s.line (fun j h => s.lone _ m _ (s.normal_sub h) ?_)
  rintro rfl
  exact (mem_insert.mp h).elim (by decide) (fun y => s.one (s.left y))

end Symbol
end NR15.Root.Flag
