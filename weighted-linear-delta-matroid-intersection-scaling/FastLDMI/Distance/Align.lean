import FastLDMI.Distance.Execute

/-! # Locations through zero-edge contraction and suppression -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B C E : Tree T W} {t : Finset T} {order : List W} {e f v i j : W}

structure Restriction (B C : Tree T W) (t : Finset T) : Prop where
  old : B.Shape
  new : C.Shape
  subset : C.verts ⊆ B.verts
  dist : ∀ i ∈ C.verts, ∀ j ∈ C.verts, C.metric i j = B.metric i j
  pos : ∀ i ∈ t, B.metric (B.pos i) (C.pos i) = 0

namespace Restriction

omit [DecidableEq W] in
theorem refl (s : B.Shape) : Restriction B B t :=
  ⟨s,s,Subset.refl _,fun _ _ _ _ => rfl,fun _ _ => Tree.metric_self ..⟩

omit [DecidableEq W] in
theorem trans (a : Restriction B C t) (b : Restriction C E t) : Restriction B E t := by
  refine ⟨a.old,b.new,b.subset.trans a.subset,fun i y j z =>
    (b.dist _ y _ z).trans (a.dist _ (b.subset y) _ (b.subset z)),?_⟩
  intro i p
  have h := b.pos i p
  rw [a.dist _ (b.old.placed i) _ (b.subset (b.new.placed i))] at h
  have := B.metric_triangle (B.pos i) (C.pos i) (E.pos i)
  have := a.pos _ p
  omega

theorem contract_equal (B : Tree T W) (u v : W) (h : e ∈ B.edges) (z : B.len e = 0)
    (i j : W) : (B.contract e u v).metric i j = B.metric i j := by
  unfold Tree.metric
  rw [← sum_erase_add _ _ h,z,ite_self,add_zero]; rfl

theorem collapse (s : B.Shape) (e : W) : Restriction B (B.collapse e) t := by
  rw [Tree.collapse]; split
  next p =>
    obtain ⟨h,z⟩ := mem_filter.mp p
    have l : B.Link e (B.src e) (B.dst e) := ⟨s,h,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨s,l.contracted,erase_subset ..,fun _ _ _ _ => contract_equal B _ _ h z _ _,?_⟩
    intro i _
    change B.metric _ (Tree.redirect _ _ _) = _
    rw [Tree.redirect]; split
    next v =>
      rw [v,Tree.metric]
      refine sum_eq_zero fun f y => ?_
      by_cases eq : f = e
      · simp [eq,z]
      rw [if_neg (fun r => eq ((s.cuts _ y _ h).mp r))]
    exact B.metric_self _
  exact refl s

theorem collapse_all (s : B.Shape) (order : List W) : Restriction B (B.collapseAll order) t := by
  induction order generalizing B with
  | nil => exact refl s
  | cons e es ih =>
    have a := collapse (t := t) s e
    exact a.trans (ih a.new)

theorem side (a : B.Junction t v e f) (m : i ∈ B.verts) (z : i ≠ v) :
    B.split e v i ↔ ¬B.split f v i := by
  have p := (B.mem_incident _ _).mp a.first
  have q := (B.mem_incident _ _).mp a.second
  have r := a.shape.route v a.link.first i m (Ne.symm z)
  refine ⟨fun x y => a.separate (r.unique ⟨p.1,p.2,x⟩ ⟨q.1,q.2,y⟩),?_⟩
  intro y
  obtain ⟨g,⟨b,h,u⟩,_⟩ := r
  have x : g ∈ B.incident v := (B.mem_incident _ _).mpr ⟨b,h⟩
  rw [a.incidence,mem_insert,mem_singleton] at x
  rcases x with rfl|rfl
  · exact u
  exact (y u).elim

theorem suppress (a : B.Junction t v e f) : Restriction B (B.suppress v e f) t := by
  refine ⟨a.shape,a.reduced_shape,erase_subset ..,?_,?_⟩
  · intro i m j h
    obtain ⟨u,p⟩ := mem_erase.mp m
    obtain ⟨z,w⟩ := mem_erase.mp h
    have fi := side a p u
    have fj := side a w z
    have l : B.split e i j ↔ B.split f i j := by
      have k : ∀ (a b c d e f : Bool), (a ≠ b ↔ ¬d ≠ e) → (a ≠ c ↔ ¬d ≠ f) →
          (b ≠ c ↔ e ≠ f) := by decide
      exact k _ _ _ _ _ _ fi fj
    rw [Tree.suppress,contract_equal _ _ _ a.relink.edge (by simp [Tree.concentrate])]
    have q := a.summed (fun a => if B.split a i j then 1 else 0) (by simp only [l])
    simpa [Tree.metric,Tree.concentrate,mul_ite] using q.symm
  intro i m
  simp [Tree.suppress,Tree.contract,Tree.concentrate,Tree.redirect,a.vanishes m,Tree.metric_self]

end Restriction
end
end FastLDMI.Distance
