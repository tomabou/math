import NR15.Flag.OrderedCombine

/-! A sequence of representatives with arbitrary priorities need
only satisfy the triangular conditions on represented labels.
This supports local flag procedures which do not explicitly extend
the product order to a fixed total order on all tuples. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}
variable [DecidableEq D]
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {blank : I} {B : Finset D}
variable {A : Type} {ord : A → A → Prop} {raw : A → V}
   {src : I → A} {w : I → V}

structure Trace (F : Type) [Field F] [Module F V] (ord : A → A → Prop)
    (raw : A → V) (src : I → A) (w : I → V) (rank : I → ℕ) : Prop where
  indep : LinearIndependent F w
  sorted : Function.Injective rank
  leading : ∀ i, Leads (high F w rank i) (raw (src i)) (w i)
  upper : ∀ i t, ord (src i) t → t ≠ src i → raw t ∈ high F w rank i
  full : ∀ a, raw a ∈ span F (Set.range w)

theorem Leads.extend (t : Leads P x y) (u : P ≤ W) : Leads W x y := by
  obtain ⟨a,b,h⟩ := t
  exact ⟨a,b,u h⟩

theorem map_high (f : V →ₗ[F] M) :
    (high F w rank i).map f = high F (f ∘ w) rank i := by
  rw [high,high,map_span,Set.image_image]
  rfl

namespace Trace
variable (a : Trace F ord raw src w rank)
include a

theorem fresh (i : I) : raw (src i) ∉ high F w rank i := by
  intro q
  apply linearIndependent_iff_notMem_span.mp a.indep i
  apply span_mono _ (((a.leading i).eq le_rfl).mp q)
  exact Set.image_mono fun j p => ⟨Set.mem_univ _,fun e =>
    (show rank i < rank j from p).ne (congrArg rank e.symm)⟩

theorem push (f : V →ₗ[F] M) (indep : LinearIndependent F (f ∘ w)) :
    Trace F ord (f ∘ raw) src (f ∘ w) rank := by
  refine ⟨indep,a.sorted,?_,?_,?_⟩
  · intro i
    rw [← map_high]
    exact (a.leading i).map f
  · intro i t b n
    rw [← map_high]
    exact mem_map_of_mem (a.upper i t b n)
  intro t
  rw [Set.range_comp,← map_span]
  exact mem_map_of_mem (a.full t)

theorem reverse_span [Finite I] (i : I) : w i ∈ span F (Set.range raw) := by
  let _ := Fintype.ofFinite I
  by_contra n
  let s := univ.filter (fun i => w i ∉ span F (Set.range raw))
  obtain ⟨j,m,t⟩ := exists_max_image s rank ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  have p : high F w rank j ≤ span F (Set.range raw) := by
    apply span_le.mpr
    rintro _ ⟨k,e,rfl⟩
    by_contra h
    exact (show rank j < rank k from e).not_ge
      (t _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (mem_filter.mp m).2 (((a.leading j).eq p).mp
    (subset_span (Set.mem_range_self _)))

end Trace
end NR15.Flag.Ordered
