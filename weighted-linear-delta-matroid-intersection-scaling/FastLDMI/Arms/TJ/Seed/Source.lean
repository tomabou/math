import FastLDMI.Arms.TJ.Seed.Needed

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

theorem outside_large {Y : V → Site V K} {Z : Finset V}
    (a : Survey h B s f Y Z) (b : Poured h B s Y Z P u)
    (e : Cross B s t f g) (r : ∃ j ∈ t, g j ≠ 0) (l : s ∪ t ⊆ v)
    (j : X ∈ P) : Outside B v X := by
  have y : Route.Flow h B f s P u := by
    refine ⟨a.clean,b.march,?_,fun i z => a.off i (b.march.sub z) (b.rest _ z)⟩
    intro X m
    obtain ⟨i,h,rfl⟩ := (b.cover X).mp m
    exact a.source _ h
  obtain ⟨i,d,rfl⟩ := (b.cover X).mp j
  rcases flow_source y j (fun r h => (a.exact r).mpr ⟨i,d,h⟩) with z|⟨k,m,h⟩
  · obtain ⟨k,p,w⟩ := r
    refine ⟨k,l (mem_union_right _ p),
      fun q => disjoint_left.mp e.disjoint (a.sub i d q) p,?_⟩
    intro j u n
    rw [e.entries _ (a.sub i d u) _ p,a.source i d _ u]
    exact mul_ne_zero (mul_ne_zero z n) w
  exact ⟨k,l (mem_union_left _ m),h⟩

theorem sparse (x : Sparse h B s D m) (n : t ⊆ s) : Sparse h B t D m :=
  ⟨fun _ a b _ c d => x.pair _ (n a) b _ (n c) d,
    fun _ a b _ c => x.row _ (n a) b _ (n c),
    fun _ a b _ c d => x.apart _ (n a) b _ (n c) d⟩

structure Child (h : V → V) (B : Matrix V V K) (s D : Finset V) (m : V → V)
    (X : Site V K) : Prop where
  input : Input h B X D m
  normal : ∀ Q, Colors B s Q → Mono X.zone Q X.normal

theorem Outside.child (x : Outside B s X) (d : X.zone ⊆ s) (v : Sparse h B s D m)
    (p : Clean h B X.zone) (a : X.Active h B) : Child h B s D m X := by
  obtain ⟨k,g,t,w⟩ := x
  have c : ∀ i ∈ X.zone, i ∈ D → X.normal i ≠ 0 → k = m i :=
    fun i j l n => v.row _ (d j) l _ g (w i j n)
  refine ⟨⟨p,a,sparse v d,?_,?_⟩,?_⟩
  · intro i e
    obtain ⟨l,b,u⟩ := mem_filter.mp e
    by_contra z
    exact t ((c i l b z).symm ▸ u)
  · intro i y b z j y' b' z'
    exact v.apart _ (d y) b _ (d y') b' ((c _ y' b' z').symm.trans (c _ y b z))
  intro Q m i y z j y' z'
  have e := m i (d y) k g (w i y z)
  have f := m j (d y') k g (w j y' z')
  omega

end Seed

end
end FastLDMI.Arms.TJ
