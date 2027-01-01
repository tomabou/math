import FastLDMI.Arms.TJ.Seed.Check

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Seed

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {X : Site V K} {L P R : List (Site V K)} {u v b : Finset V}
    {i j : V} {Q : V → ℤ}
open Shield

open Coordinates

theorem ordinary (k : Clean h B X.zone) (a : X.Active h B)
    (w : Sparse h B X.zone D m) :
    ∃ z ∈ X.zone, z ∉ D := by
  by_cases y : X.pivot ∈ D
  · obtain ⟨u,e,b⟩ := k.binary.mate X.pivot
    have j := k.whole _ a.mem _ e
    exact ⟨u,j,fun f => b (w.pair _ a.mem y _ j f e)⟩
  exact ⟨X.pivot,a.mem,y⟩

theorem ordinary_sub (d : Axis V) (k : Clean h B X.zone) (a : X.Active h B)
    (w : Sparse h B X.zone D m) :
    ∃ z ∈ X.zone, z ∉ D ∧ (substitute d D X).result = singletonSite K X.zone z := by
  unfold substitute
  dsimp only
  cases h : List.find? _ _ with
  | none =>
    obtain ⟨z,l,p⟩ := ordinary k a w
    exact (List.find?_eq_none.mp h z (mem_order.mpr l) (decide_eq_true p)).elim
  | some z =>
    exact ⟨_,mem_order.mp (List.mem_of_find?_eq_some h),of_decide_eq_true
      (List.find?_some (p:=fun i => decide (i ∉ D)) h),rfl⟩

theorem tiny_child (k : Clean h B X.zone) (n : X.zone.card ≤ 2)
    (w : Sparse h B X.zone D m) (y : a ∈ X.zone) (z : a ∉ D) :
    Child h B s D m (singletonSite K X.zone a) := by
  have f : ∀ j ∈ D, Star.unitVec K a j = 0 :=
    fun j p => by simp [show j ≠ a from fun e => z (e ▸ p)]
  refine ⟨⟨k,k.single y n,w,fun i e => f i (mem_filter.mp e).2.1,
    fun i _ e d => (d (f i e)).elim⟩,?_⟩
  intro Q _ i _ w j _ v
  change Star.unitVec K a i ≠ 0 at w
  change Star.unitVec K a j ≠ 0 at v
  have e : i = a := Classical.byContradiction fun z => w (by simp [z])
  have g : j = a := Classical.byContradiction fun z => v (by simp [z])
  rw [e,g]

theorem tiny_spec [DecidableEq K] (d : Axis V)
    (k : Clean h B X.zone) (a : X.Active h B) (n : X.zone.card ≤ 2)
    (w : Sparse h B s D m) (e : X.zone ⊆ s) :
    Slice h B X.zone [(normalize d B s D X).result] ∧
    Child h B s D m (normalize d B s D X).result := by
  by_cases u : Outside B s X
  · rw [normalize_eq u]
    exact ⟨.one k a n,u.child e w k a⟩
  obtain ⟨z,y,b,t⟩ := ordinary_sub d k a (sparse w e)
  simp [normalize,check_spec,u,t]
  exact ⟨.one (X:=singletonSite K X.zone z) k (k.single y n) n,tiny_child k n (sparse w e) y b⟩

end Seed

end
end FastLDMI.Arms.TJ
