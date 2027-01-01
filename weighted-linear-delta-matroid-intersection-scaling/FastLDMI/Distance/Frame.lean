import FastLDMI.Distance.Retreat
import FastLDMI.Numeric.Individual

/-! # Realized forest during the interior of a price change -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar Motion
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] [Field K]
  {B : Tree T W} {S : Chart T I K} {D : MatrixD (Axes T I) W}
  {x : Store (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
  {P : Finset W} {u : W → ℕ} {i j : T} {c : ℤ}

structure Frame (B : Tree T W) (S : Chart T I K) (D : MatrixD (Axes T I) W)
    (x : Store (Axes T I) K) (L : Matrix (Axes T I) (Axes T I) K) : Prop where
  shape : B.Shape
  alt : Alt S.mat
  grid : Grid B S.live D
  forest : Forest (plant S) All x L
  placed : Placed (sites B D) (fare B) x.toBed

def moving (B : Tree T W) (t : Finset T) (P : Finset W) :=
  t.filter fun i => B.pos i ∈ P

def movers (B : Tree T W) (S : Chart T I K) (P : Finset W) :=
  terms I (moving B S.live P)

def Strict (B : Tree T W) (S : Chart T I K) (q : Axes T I → ℤ) (P : Finset W) :=
  ∀ i j f, i ≠ j → B.pos i ∈ P → B.pos i = B.pos j → S.valid {i,j} f →
    0 < residual S q {i,j} f

def Sync (B : Tree T W) (S : Chart T I K) (q : Axes T I → ℤ) (P : Finset W) (c : ℤ) :=
  ∀ i ∈ S.live, B.pos i ∈ P → q (inl i) % 2 = c % 2

omit [Fintype T] [Fintype I] [Field K] in
theorem active (r : Sync B S x.q P c) : Active (plant S) x (movers B S P) c := by
  refine ⟨singles S _,?_⟩
  intro i h; obtain ⟨j,e,rfl⟩ := mem_image.mp h
  exact r j (mem_filter.mp e).1 (mem_filter.mp e).2

namespace Frame
variable (a : Frame B S D x L)
include a

omit [DecidableEq W] [Fintype T] [Fintype I] in
theorem locality : LocalTo (sites B D) (tight x.q x.B) :=
  a.placed.price.localize fun _ _ => positive

omit [Fintype T] [Fintype I] in
theorem equal_sites (b : B.Clean (B.pos i)) (v : i ∈ S.live) (w : j ∈ S.live)
    (e : sites B D (inl i) = sites B D (inl j)) : B.pos i = B.pos j := by
  have u := (a.grid.label (inl i)).from (a.shape.placed i) (a.grid.live _ v) (a.shape.placed j)
  have h := same_iff.mp e _ (a.shape.placed j)
  rw [a.grid.live _ w,u] at h
  exact (b.zero a.shape rfl h).symm

theorem equality (b : B.Clean (B.pos i)) (v : i ∈ S.live) (w : j ∈ S.live)
    (e : Equality (plant S) x.q {inl i,inl j}) : B.pos i = B.pos j :=
  a.equal_sites b v w (a.placed.separate (fun _ _ => positive) a.forest.toSurface a.alt rfl rfl e)

theorem stopped (b : ∀ v ∈ P, B.Clean v) (r : Strict B S x.q P) :
    Stopped x.m (tight x.q x.B) (movers B S P) := by
  intro i p
  obtain ⟨v,j,w,h,e⟩ := (a.forest.toSurface.pivotable (singles S (moving B S.live P)) a.alt i).mp p
  obtain ⟨i,hi,rfl⟩ := mem_image.mp v
  obtain ⟨j,hj,rfl⟩ := mem_image.mp w
  obtain ⟨y,n⟩ := mem_filter.mp hi
  obtain ⟨z,_⟩ := mem_filter.mp hj
  have eq := a.equality (b _ n) y z e
  have m : ({inl i,inl j} : Finset (Axes T I)) = terms I {i,j} := by simp [terms]
  rw [m,zero_residual] at e
  obtain ⟨d,k,f⟩ := e
  exact (r i j d (fun t => h (congrArg inl t)) n eq ⟨by grind,k⟩).ne f.symm

theorem other (b : ∀ v ∈ P, B.Clean v) (v : i ∈ S.live) (z : B.pos i ∉ P) :
    ∀ j ∈ movers B S P, sites B D j ≠ sites B D (inl i) := by
  intro j h e
  obtain ⟨j,p,rfl⟩ := mem_image.mp h
  obtain ⟨w,n⟩ := mem_filter.mp p
  exact z (a.equal_sites (b _ n) w v e ▸ n)

end Frame
end
end FastLDMI.Distance
