import FastLDMI.Distance.Light
import FastLDMI.Numeric.Entry.Initial

/-! # Initial price forest at a signed digit -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Mount
open Numeric Entry Distance Arbor Polar
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I] [Field K]
  [Fintype T] [Fintype I]
  {S : Initial T W I K} {l : ℤ} {F : Finset I → Prop} {c : I → ℤ} {g : ℤ}

def head : Axes T I → Axes T I
  | inl i => inl i
  | inr (inl i) | inr (inr i) => inr (inl i)

def price (p : Axes T I → ℤ) := fun i => 2 * p i

def contact (A : Matrix (Axes T I) (Axes T I) K) :=
  Matrix.of fun i j => if head i = head j then 0 else -A i j

def twigs (A : Matrix (Axes T I) (Axes T I) K) : Axes T I → Twig (Axes T I) K
  | inl _ => .point
  | inr _ => .pair 1 (-A)

def materialize (A : Matrix (Axes T I) (Axes T I) K) (p : Axes T I → ℤ) :
    Store (Axes T I) K := ⟨⟨head,price p,contact A⟩,twigs A⟩

def start (S : Initial T W I K) := materialize (Matrix.of S.mat) S.prices

def distances (S : Initial T W I K) : MatrixD (Axes T I) W :=
  fun i => (twice S.tree).metric (S.tree.place S.site i)

omit [DecidableEq W] [Fintype T] [Fintype I] in
theorem restricted {U V : Type} [DecidableEq U] [DecidableEq V] {C : V → Prop} {e : U → V}
    (a : Span C e) : (1 : Matrix V V K).submatrix e e = 1 := by
  ext i j; simp [one_apply,a.inj.eq_iff]

omit [DecidableEq W] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem fixed (i : Axes T I) : head (head i) = head i := by rcases i with _|(_|_) <;> rfl

omit [Field K] [DecidableEq W] [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] in
theorem same (S : Initial T W I K) (i : Axes T I) :
    S.tree.place S.site (head i) = S.tree.place S.site i := by rcases i with _|(_|_) <;> rfl

namespace Cert
variable (a : S.Cert F c g)
include a

omit [DecidableEq W] [DecidableEq T] [DecidableEq I] in
theorem price_bound :
    Respects (-(price S.prices)) (price S.prices) (-Matrix.of S.mat) := by
  intro i j k
  have t := a.safe i j (neg_ne_zero.mp k)
  simp only [price,Pi.neg_apply]
  omega

theorem pair (l : ℤ) (i : I) :
    Pair (plant (S.face l c).chart) (fun j => head j = (inr (inl i) : Axes T I))
      (inr (inl i)) (price S.prices) 1 1 (-Matrix.of S.mat) := by
  refine ⟨?_,by simp [plant,mate],rfl,?_,?_,fun _ _ _ _ => rfl,?_,?_,
    fun _ _ _ _ n => price_bound a n⟩
  · rintro (j|j|j) <;> simp [plant,head,mate]
  · simp [price,plant,mate]
  · have t := congrFun a.signed i
    change 2 * S.prices (inr (inl i)) + 2 * S.prices (inr (inr i)) = c i + c i
    unfold pairSum at t; omega
  · intro U _ _ e s; rw [restricted s,det_one]; exact isUnit_one
  intro U _ _ e s
  rw [restricted s]; simp [Table.inBasis]; rfl

theorem realized (l : ℤ) (i : Axes T I) :
    Real (plant (S.face l c).chart) (fun j => head j = head i) (head i)
      (price S.prices) 1 ((start S).nodes (head i)) := by
  rcases i with i|(i|i)
  · apply Real.point
    refine ⟨?_,rfl,one_apply_eq _⟩
    rintro (j|j|j) <;> simp [head]
  · exact .pair (pair a l i)
  exact .pair (pair a l i)

theorem forest (l : ℤ) :
    Forest (plant (S.face l c).chart) All (start S) 1 := by
  refine Forest.of_all a.alt fixed (LocalTo.one _) (by simp) ?_ ?_ (realized a l)
  · ext i j; simp [start,materialize,contact,exterior,Table.inBasis,plant,Initial.face,beginFace]
  intro i j n
  apply price_bound a
  intro z; exact n (by simp [start,materialize,contact,show S.mat i j = 0 from neg_eq_zero.mp z])

end Cert
end
end FastLDMI.Mount
