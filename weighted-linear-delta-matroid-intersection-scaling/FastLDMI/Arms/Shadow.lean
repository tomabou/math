import FastLDMI.Arms.Hit

/-! # Every earlier component has a nonzero incoming direction

A probe supported on a missed component and proportional to its normal
cannot succeed. Applying this twice proves reachability without a dimension
argument or a choice of bases on the subspaces.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}
    {X Y : Site V K} {L P : List (Site V K)}

theorem Cross.clean (x : X.Active h B) (c : Cross B X.zone t f g)
    (k : Clean h B (X.zone ∪ t)) : Clean h B t := by
  exact k.restrict subset_union_right (by
    have y := k.whole.diff x.whole
    rwa [union_sdiff_cancel_left c.disjoint] at y)

omit [DecidableEq V] in
theorem Site.Active.off_self (x : X.Active h B) : X.off X.normal := by
  intro j _;rw [x.one,one_mul]

omit [DecidableEq V] in
theorem Site.Active.conflict (_x : X.Active h B) (k : X.off f) (l : X.off g)
    (a : hit h B X.zone f g) : False := by
  by_cases p : g X.pivot = 0
  · exact a.flip.nonzero (fun i m => by rw [l _ m,p,zero_mul])
  apply a.indep (f X.pivot / g X.pivot)
  intro i m; rw [k _ m,l _ m,← mul_assoc,div_mul_cancel₀ _ p]

theorem March.shadow (q : March h B s P (X.zone ∪ t))
    (c : Cross B X.zone t X.normal (B X.pivot))
    (x : X.Active h B) (k : Clean h B s)
    (a : ∀ Y ∈ P, X.off (B Y.pivot))
    (b : X.off f) (d : X.off g) (e : ∀ j ∈ s, j ∉ X.zone → g j = 0)
    (w : hit h B s f g) : False := by
  induction P generalizing s f with
  | nil =>
    obtain rfl := q.last
    have l := k.restrict subset_union_left x.whole
    have z (j) (m : j ∈ t) := e j (mem_union_right _ m) (disjoint_left.mp c.disjoint.symm m)
    rcases c.cases l (c.clean x k) w with v|v|v|v
    · exact x.conflict b d v
    · exact v.flip.nonzero z
    · exact x.conflict x.off_self b v.1
    exact x.conflict x.off_self d v.1
  | cons Y P ih =>
    obtain ⟨u,y,rfl,m,n⟩ := q.step
    have k₁ := k.restrict subset_union_left y.whole
    have k₂ := m.clean y k
    have small : X.zone ⊆ u := subset_union_left.trans n.sub
    have z (j) (p : j ∈ Y.zone) := e j (mem_union_left _ p)
      (disjoint_left.mp (m.disjoint.mono_right small) p)
    have step (r) (l : X.off r) :=
      ih n k₂ (fun _ v => a _ (.tail _ v)) l (fun _ p => e _ (mem_union_right _ p))
    rcases m.cases k₁ k₂ w with v|v|v|v
    · exact v.flip.nonzero z
    · exact step _ b v
    · exact step _ (a Y (.head _)) v.2
    exact v.1.flip.nonzero z

theorem March.awake (q : March h B Y.zone P (X.zone ∪ t))
    (c : Cross B X.zone t X.normal (B X.pivot))
    (x : X.Active h B) (k : Clean h B Y.zone) (y : Y.Active h B)
    (hsub : X.zone ⊂ Y.zone) :
    ¬ X.off Y.normal ∨ ∃ H ∈ P, ¬ X.off (B H.pivot) := by
  by_contra! bad
  obtain ⟨b,a⟩ := bad
  let e := piece X.zone X.normal
  have v : X.off e := fun i n => by simp [e,piece,n,x.mem,x.one]
  have p : Y.off e := by
    by_contra l
    exact q.shadow c x k a b v (fun _ _ j => if_neg j) (y.power e l)
  have ne : e Y.pivot ≠ 0 := by
    intro l
    have z := p X.pivot (hsub.1 x.mem)
    rw [l,zero_mul] at z
    simp [e,piece,x.mem,x.one] at z
  have z (i) (n : i ∈ Y.zone) (m : i ∉ X.zone) : Y.normal i = 0 :=
    (mul_eq_zero.mp ((p _ n).symm.trans (if_neg m))).resolve_left ne
  obtain ⟨i,n,m⟩ := exists_of_ssubset hsub
  let r := Star.unitVec K i
  have d : X.off r := by
    apply x.aligned
    refine ⟨0,fun j u => ?_⟩
    have d : j ≠ i := fun v => m (v ▸ u)
    simp [r,d]
  have w : ¬Y.off r := by
    intro l
    have g := l _ n
    simp [z _ n m,r] at g
  exact q.shadow c x k a d b z (y.power _ w).flip

end FastLDMI.Arms
