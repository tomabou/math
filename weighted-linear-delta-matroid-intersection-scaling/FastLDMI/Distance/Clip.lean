import FastLDMI.Distance.Align

/-! # No arithmetic on label entries is needed while aligning the tree -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B C : Tree T W} {t : Finset T} {order : List W} {e f v i j : W}

namespace Restriction

theorem prune (s : B.Shape) (p : B.Positive) (h : ∀ i, i ∈ order) (v : W) :
    Restriction B (B.prune t order v) t := by
  by_cases a : v ∈ B.verts ∧ B.Vacant t v
  · obtain ⟨e,f,y,b⟩ := Tree.prune_spec s p h a.1 a.2
    rw [b]; exact suppress y
  rw [Tree.prune,if_neg a]; exact refl s

theorem prune_all (s : B.Shape) (o : B.OddCuts t) (p : B.Positive) (h : ∀ i, i ∈ order)
    (l : List W) : Restriction B (l.foldl (fun A v => A.prune t order v) B) t := by
  induction l generalizing B with
  | nil => exact refl s
  | cons e es ih =>
    have b := Tree.pruned_one s o p h e
    exact (prune s p h e).trans (ih b.shape b.odd b.positive)

theorem normalize (s : B.Shape) (o : B.OddCuts t) (h : ∀ i, i ∈ order) :
    Restriction B (B.normalize t order) t := by
  have b := Tree.collapsed s o order
  exact (collapse_all s order).trans (prune_all b.shape b.odd (b.positive h) h order)

variable (p : Restriction B C t)
include p

omit [DecidableEq W] in
theorem doubled : Restriction (twice B) (twice C) t := by
  refine ⟨twice_shape p.old,twice_shape p.new,p.subset,?_,?_⟩
  · intro i a j b; rw [twice_metric,twice_metric,p.dist i a j b]
  intro i a
  change (twice B).metric (B.pos i) (C.pos i) = _
  rw [twice_metric,p.pos i a,Nat.mul_zero]

omit [DecidableEq W] in
theorem label {d : W → ℕ} (q : Label B d) : Label C d := by
  constructor
  · intro i a j b; rw [p.dist _ b _ a]; exact q.upper (p.subset a) (p.subset b)
  intro i a j b; rw [p.dist _ a _ b]; exact q.lower (p.subset a) (p.subset b)

omit [DecidableEq W] in
theorem grid {D : MatrixD (Axes T I) W} (a : Grid B t D) : Grid C t D :=
  ⟨fun i => p.label (a.label i),fun i h =>
    ((a.label _).from (p.old.placed i) (a.live _ h) (p.subset (p.new.placed i))).trans (p.pos i h)⟩

omit [DecidableEq W] in
theorem smaller (d e : W → ℕ) :
    Distance.dist C (point C d) (point C e) ≤ Distance.dist B (point B d) (point B e) :=
  dist_le.mpr fun i => dist_le.mp (le_refl (Distance.dist B (point B d) (point B e))) ⟨i.val,p.subset i.property⟩

omit [DecidableEq W] in
theorem placed {V : Type} [Field K] {D : MatrixD V W} {x : Bed V K}
    (a : Placed (sites B D) (fare B) x) : Placed (sites C D) (fare C) x := by
  refine ⟨fun i => same_iff.mpr fun j h => same_iff.mp (a.fixed i) j (p.subset h),?_⟩
  intro i j n
  exact le_trans (Int.ofNat_le.mpr (p.smaller _ _)) (a.price n)

end Restriction

theorem SetUp.align [Field K] [DecidableEq T] [DecidableEq I] {S : Chart T I K}
    {D : MatrixD (Axes T I) W} {x : Store (Axes T I) K}
    (a : SetUp B S D x) (o : B.OddCuts S.live) (h : ∀ i, i ∈ order) :
    SetUp (B.normalize S.live order) S D x := by
  have v := (Restriction.normalize a.shape o h).doubled
  obtain ⟨L,b⟩ := a.ready
  exact ⟨⟨L,v.new,b.alt,v.grid b.grid,b.forest,v.placed b.placed⟩,a.price⟩

end
end FastLDMI.Distance
