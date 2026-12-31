import Rank2.Forest.ExposureLaws

/-! A marked connected instance yields a root pair with a
common neighbor. Atomicity gives a crossing error at every
proper two-sided separation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

variable {X Y T V : Set (Fin m)}


theorem spread_group {I : Type} {E : I → I → Prop} {X : Set I}
    (hs : ∀ i ∈ X, ∀ j ∈ X, E i j → E j i) {x : I} (hx : x ∈ X) :
    Star.Spread E (Star.group E X x) := by
  have h (i) (hi : i ∈ Star.group E X x) :
      Star.group E X x ⊆ Star.group E X i :=
    fun _ hj => Star.group_trans (Star.group_symm hs hx hi) hj
  rintro U hu ⟨i,hi⟩ hU
  refine Set.Subset.antisymm hu ?_
  intro j hj
  exact (h _ (hu hi) hj).2 _ (hu.trans (Star.group_sub ..)) hi
    (fun p hp q hq he => hU p hp q (Star.group_stable _ _ _ p (hu hp) q hq he) he)

def Crosses (W : Cells m K) :=
  ∀ ⦃x r⦄, Edge W x r → ∀ X : Set (Fin m), x ∈ X → r ∉ X →
    X.Nontrivial → Xᶜ.Nontrivial → ∃ u ∈ X, ∃ t ∉ X, ¬FitsCells W x r u t

theorem crosses (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hp : Atomic (system hl ha) Set.univ) : Crosses (Rect.normal a C b) := by
  intro x r he X hx hr hX hY
  by_contra! h
  have hb : (system hl ha).Across x r X (Set.univ \ X) := fun u hu t ht => h u hu t ht.2
  rcases hp X (Set.subset_univ _) (hb.between he) with h₁|h₂
  · exact hX.not_subsingleton h₁
  exact hY.not_subsingleton (fun _ hi _ hj => h₂ ⟨trivial,hi⟩ ⟨trivial,hj⟩)

theorem linked (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hc : Linked (system hl ha) Set.univ) : Star.Spread (Edge (Rect.normal a C b)) Set.univ := by
  intro X hx hn ho
  apply Set.Subset.antisymm hx
  intro i hi
  by_contra h
  obtain ⟨u,hu,t,ht,he⟩ := hc X hx hn ⟨i,hi,h⟩
  exact ht.2 (ho u hu t ht.1 he)

theorem Good.boundary (hg : Good W) (hy : defect W y x ≠ 0) (hx : Edge W x r)
    (hr : defect W y r = 0) : Edge W y r := by
  by_contra h
  exact hy ((hg.same (hg.absent hy) h hx).trans hr)

theorem Good.start (hg : Good W) (hc : Star.Spread (Edge W) Set.univ) (hm : Marked W) :
    ∃ x y r, Fork W x y r := by
  obtain ⟨y,x,hx⟩ := hm
  let X := {i | defect W y i ≠ 0}
  have hn : X ≠ Set.univ := by
    intro e
    have hy : y ∈ X := e.symm ▸ Set.mem_univ _
    exact (hg.distinct hy) rfl
  obtain ⟨u,hu,r,hr,he⟩ := hc.edge (Set.subset_univ X) ⟨x,hx⟩ hn
  exact ⟨u,y,r,(hg.fork (hg.boundary hu he (not_not.mp hr.2)) he hu).swap⟩

theorem Good.col_self (hg : Good W) (he : Edge W x r) (u) :
    FitsCells W x r u r :=
  Web.fits_col (G := web W hg.alternates) he u

theorem Good.row_self (hg : Good W) (he : Edge W x r) (t) :
    FitsCells W x r x t :=
  Web.fits_row (G := web W hg.alternates) he t

theorem Good.propagate (hg : Good W) (he : Edge W v r)
    (h : FitsCells W v r u t) (h' : FitsCells W x r v t) :
    FitsCells W x r u t :=
  Web.Fits.prop (G := web W hg.alternates) (x := v) (y := r)
    (u := u) (w := t) (i := x) (z := r) h (hg.col_self he u) h'

theorem Good.via (hg : Good W) (he : Edge W x r)
    (h : FitsCells W y r u t) (h' : FitsCells W y r x t) :
    FitsCells W x r u t :=
  Web.Fits.extend (G := web W hg.alternates) (i := y) (z := r)
    (u := u) (w := t) (x := x) (y := r) h h' (hg.col_self he u)

end Rank2.Expose

