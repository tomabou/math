import NR15.Root.PipeProject

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
open Hall
variable (w : Table R V r A B) (h : Hall.Light (plus r R) (plus r V) B H)
include w h

theorem Table.relay (q : i ∈ H ∩ R) : r i ∈ H := by
  obtain ⟨u,v⟩ := mem_inter.mp q
  by_cases z : r i = i
  · rwa [z]
  have t := w.transit _ v z
  by_contra n
  have e := h.quiet _ (lift t) n _ u
  rw [(w.wire _ t z).one _ v,ite_eq_left rfl] at e
  exact one_ne_zero e

theorem Table.cover : plus r (H ∩ R) = H := by
  ext i
  rw [mem_plus]
  refine ⟨fun m => m.elim (fun e => (mem_inter.mp e).1) ?_,?_⟩
  · rintro ⟨j,u,rfl⟩
    exact w.relay h u
  intro m
  by_cases n : i ∈ R
  · exact .inl (mem_inter.mpr ⟨m,n⟩)
  obtain ⟨j,u,rfl⟩ := (mem_plus.mp (h.sub m)).resolve_left n
  have d : r j ≠ j := fun e => n (e.symm ▸ u)
  have f := w.transit _ u d
  obtain ⟨k,a,v⟩ := h.lit _ (mem_inter.mpr ⟨lift f,m⟩)
  have t := w.wire _ f d
  rcases mem_plus.mp (h.sub a) with y|⟨k₀,y,rfl⟩
  · exact .inr ⟨k,mem_inter.mpr ⟨a,y⟩,by_contra fun z => v ((t.one _ y).trans (ite_eq_right z))⟩
  exact (v (t.blank _ y)).elim

theorem Table.light : Hall.Light R V A (H ∩ R) := by
  refine ⟨inter_subset_right,fun _ e => mem_inter.mpr
    ⟨h.base (w.sdiff.symm.subset e),(mem_sdiff.mp e).1⟩,?_,?_⟩
  · intro j n l i q
    rw [← (w.flow _ n).copy _ (mem_inter.mp q).2]
    exact h.quiet _ (more n) (fun m => l (mem_inter.mpr ⟨m,w.sub n⟩)) _ (w.relay h q)
  intro j m
  obtain ⟨u,v⟩ := mem_inter.mp m
  obtain ⟨i,y,z⟩ := h.lit _ (mem_inter.mpr ⟨more u,(mem_inter.mp v).1⟩)
  rw [← w.cover h] at y
  rcases mem_plus.mp y with q|⟨k,q,rfl⟩
  · have a := (mem_inter.mp q).2
    have b : r i = i := by_contra fun e => z ((w.flow _ u).blank _ a e)
    exact ⟨i,q,fun e => z (b ▸ ((w.flow _ u).copy _ a).trans e)⟩
  exact ⟨k,q,fun e => z (((w.flow _ u).copy _ (mem_inter.mp q).2).trans e)⟩

end NR15.Root.Pipe
