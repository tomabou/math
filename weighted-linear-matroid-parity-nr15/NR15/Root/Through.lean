import NR15.Root.OneStar

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


theorem hit_neg : Hit K S (-f) g ↔ Hit K S f g := by
  simp only [Hit,neg_dotProduct,neg_eq_zero]

theorem End.cross (a : Alt K) (l : Later K (slice Q c) T) (e : End Q c p)
    (b : Disjoint Q T) (s : S ⊆ Q) : Cross K S T c (-emits K p) := by
  refine ⟨a,b.mono_left s,?_⟩
  intro i m j n
  have w := l _ (e.correction (on_axis (s n))) i m
  rw [dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,sub_eq_zero] at w
  have d : emits K p i = -(K i ⬝ᵥ p) := by
    change (∑ j, K j i*p j) = -∑ j, K i j * p j
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [a.entry,neg_mul]
  rw [Pi.neg_apply,d,neg_neg,w,mul_comm]

theorem End.through_group (a : Alt K) (l : Later K (slice Q c) T) (e : End Q c p)
    (b : Disjoint Q T) (s : S ⊆ Q) (u : Flat K S) (v : Flat K T) :
    Hit K (S ∪ T) f g ↔
      ∃ x, Ray K S c x ∧ Hit K T (emits K p) (row f g x) := by
  rw [(e.cross a l b s).through u v]
  simp only [hit_neg]

theorem Hit.vector (h : Hit K S f g) (n : r ≠ 0) : Hit K S f (r • g) := by
  intro x m b t
  rw [smul_dotProduct,smul_eq_mul] at t
  exact h _ m b ((mul_eq_zero.mp t).resolve_left n)

theorem Hit.unvector (h : Hit K S f (r • g)) : Hit K S f g :=
  fun _ m t v => h _ m t (by rw [smul_dotProduct,v,smul_zero])

theorem row_scale (f g x : I → F) (r : F) : row f g (r • x) = r • row f g x := by
  simp [row,dotProduct_smul,smul_sub,smul_smul]

theorem Cross.through_ray (u : Cross K S T c d) (l : Flat K S) (m : Flat K T)
    (v : Ray K S c x) :
    Hit K (S ∪ T) f g ↔ Hit K T d (row f g x) := by
  rw [u.through l m]
  constructor
  · rintro ⟨y,a,b⟩
    obtain ⟨r,rfl⟩ := v.gen _ a.rad a.orth
    rw [row_scale] at b
    exact b.unvector
  exact fun b => ⟨x,v,b⟩

theorem at_pair (a : Alt K) (k : K i j = 0) (n : i ≠ j) :
    Ray K {i,j} (axis F j) (axis F i) := by
  refine ⟨⟨on_axis (mem_insert_self ..),?_⟩,?_,?_,?_⟩
  · intro v m
    change K v ⬝ᵥ axis F i = 0
    rw [dot_axis]
    rcases mem_insert.mp m with rfl|y
    · exact a.diagonal _
    rw [mem_singleton.mp y,a.entry,k,neg_zero]
  · rw [axis_dot]; simp [axis,n.symm]
  · exact fun e => (one_ne_zero : (1:F) ≠ 0) (by simpa [axis] using congrFun e i)
  intro y v c
  rw [axis_dot] at c
  refine ⟨y i,?_⟩
  ext z
  by_cases u : z = i
  · simp [axis,u]
  by_cases m : z = j
  · rw [m,c]; simp [axis,n.symm]
  simp [axis,u,v.1 z (by simp [m,u])]

theorem pair_through (a : Alt K) (k : K i j = 0) (n : i ≠ j)
    (l : ∀ u ∈ T, K u i = 0) (b : Disjoint ({i,j} : Finset I) T)
    (u : Flat K {i,j}) (m : Flat K T) :
    Hit K ({i,j} ∪ T) f g ↔ Hit K T (K j) (row f g (axis F i)) := by
  have v : Cross K {i,j} T (axis F j) (-K j) := by
    refine ⟨a,b,?_⟩
    intro t d s h
    rcases mem_insert.mp h with rfl|r
    · simp [l t d,axis,n]
    rw [mem_singleton.mp r,a.entry]
    simp [axis]
  rw [v.through_ray u m (at_pair a k n),hit_neg]

end NR15.Root.Flag
