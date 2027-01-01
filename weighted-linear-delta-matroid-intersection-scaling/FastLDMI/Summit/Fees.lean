import FastLDMI.Summit.Input

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}


variable {D : Finset (Axes T I)}

def Adjust (F Q : Chart T I K) (D : Finset (Axes T I)) :=
  Q.mat = F.mat ∧ (∀ i, F.fee i ≤ Q.fee i ∧ Q.fee i - F.fee i ≤ 4 ∧
    (Q.fee i ≠ F.fee i → inr (inl i) ∈ D ∧ inr (inr i) ∈ D))

theorem observed (y : Numeric.Face T I K) : Adjust y.chart (y.watch univ).chart univ := by
  refine ⟨rfl,fun i => ?_⟩
  simp only [Numeric.Face.watch,mem_univ,implies_true,and_true]
  split <;> omega

theorem lifted (F : Chart T I K) (A : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    Adjust (F.forward A t d 0) (F.forward A t d 4) (axes t d) := by
  refine ⟨rfl,fun i => ?_⟩
  by_cases b : i ∈ d <;> simp [Chart.forward,b]

theorem invol : Function.Involutive (mate : Axes T I → Axes T I) := by
  rintro (i|i|i) <;> rfl

theorem whole (a : Adjust F Q D) (cl : ∀ i, mate i ∈ D ↔ i ∈ D) (p : Alt F.mat)
    (f : Forest (plant F) All X L) (h : Tier.Normal (allRows T I) .empty All X)
    (b : Bounded M R X) (z : RidgeTag.Children (plant F) All D X L ∨ univ ⊆ D) :
    Dell.Whole M R (plant F) (plant Q) D X L := by
  have ma : (plant Q).mat = (plant F).mat := congrArg Matrix.of a.1
  have j : ∀ i, (plant F).pay i ≤ (plant Q).pay i ∧
      (plant Q).pay i - (plant F).pay i ≤ 4 ∧
      ((plant Q).pay i ≠ (plant F).pay i → i ∈ D) := by
    rintro (i|i|i)
    · exact ⟨le_refl _,by simp [plant],fun v => (v rfl).elim⟩
    · exact ⟨(a.2 i).1,(a.2 i).2.1,fun v => ((a.2 i).2.2 v).1⟩
    exact ⟨(a.2 i).1,(a.2 i).2.1,fun v => ((a.2 i).2.2 v).2⟩
  refine ⟨by rw [Dell.univAll];exact f,by rw [Dell.univAll];exact h,
    ⟨p,ma,invol,rfl,fun i _ => (j i).1⟩,b,?_,?_,cl,fun i m =>
      by_contra fun v => m ((j i).2.2 v),fun i => (j i).2.1,?_⟩
  · rintro (i|i|i) <;> simp [plant,mate]
  · rintro (i|i|i) <;> rfl
  intro i hi
  rcases z with z|w
  · left
    have t := z i trivial
    rw [← Dell.univAll,(Small.mem_sons.mp hi).2,← Small.part_def] at t
    exact t
  exact Or.inr w


end
end FastLDMI.Summit
