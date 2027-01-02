import NR15.Flag.OrderedTrace

/-! Scalar verification of triangular output order. It is enough
to return the highest surviving displayed column with a successful
and locally maximal label on every linear test. -/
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

def Quiet (w : I → V) (rank : I → ℕ) (i : I) (e : Dual F V) :=
  ∀ j, rank i < rank j → e (w j) = 0

structure Queried (F : Type) [Field F] [Module F V] (ord : A → A → Prop)
    (raw : A → V) (src : I → A) (w : I → V) (rank : I → ℕ) : Prop where
  indep : LinearIndependent F w
  sorted : Function.Injective rank
  skip : ∀ e : Dual F V, (∀ i, e (w i) = 0) → ∀ a, e (raw a) = 0
  found : ∀ i (e : Dual F V), Quiet w rank i e → e (w i) ≠ 0 → e (raw (src i)) ≠ 0
  top : ∀ i (e : Dual F V), Quiet w rank i e → e (w i) ≠ 0 →
    ∀ a, ord (src i) a → e (raw a) ≠ 0 → a = src i

namespace Queried
variable (h : Queried F ord raw src w rank)
include h

theorem fresh (i : I) : w i ∉ high F w rank i := by
  intro t
  apply linearIndependent_iff_notMem_span.mp h.indep i
  apply span_mono _ t
  exact Set.image_mono fun j p => ⟨Set.mem_univ _,fun e =>
    (show rank i < rank j from p).ne (congrArg rank e.symm)⟩

theorem leading (i : I) :
    Leads (high F w rank i) (raw (src i)) (w i) := by
  let P := high F w rank i
  have a : w i ∈ P ⊔ span F {raw (src i)} := by
    by_contra n
    obtain ⟨e,t,u⟩ := outside n
    exact h.found i e
      (fun j q => u _ (Submodule.mem_sup_left (subset_span ⟨j,q,rfl⟩))) t
      (u _ (Submodule.mem_sup_right (subset_span (Set.mem_singleton _))))

  obtain ⟨z,t,_,u,q⟩ := Submodule.mem_sup.mp a
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp u
  have e : b ≠ 0 := by
    intro m
    rw [m,zero_smul,add_zero] at q
    exact h.fresh i (q ▸ t)
  refine ⟨b⁻¹,inv_ne_zero e,?_⟩
  rw [← q,smul_add,inv_smul_smul₀ e,add_comm,sub_add_eq_sub_sub,sub_self,zero_sub]
  exact P.neg_mem (P.smul_mem b⁻¹ t)

theorem strict (i : I) (a : A) (m : ord (src i) a) (d : a ≠ src i) :
    raw a ∈ high F w rank i := by
  by_contra n
  obtain ⟨e,t,u⟩ := outside n
  obtain ⟨f,v,z⟩ := outside (h.fresh i)
  have p : Quiet w rank i e := fun j q => u _ (subset_span ⟨j,q,rfl⟩)
  have r : Quiet w rank i f := fun j q => z _ (subset_span ⟨j,q,rfl⟩)
  have x : e (w i) = 0 := by_contradiction fun l => d (h.top _ _ p l _ m t)
  have y : f (raw a) = 0 := by_contradiction fun l => d (h.top _ _ r v _ m l)
  have g : Quiet w rank i (e+f) := fun j q => by simp [p _ q,r _ q]
  exact d (h.top _ _ g (by simpa [x] using v) _ m (by simpa [y] using t))

theorem trace : Trace F ord raw src w rank := by
  refine ⟨h.indep,h.sorted,h.leading,h.strict,?_⟩
  intro a
  by_contra n
  obtain ⟨e,t,u⟩ := outside n
  exact t (h.skip _ (fun i => u _ (subset_span (Set.mem_range_self _))) a)

end Queried
end NR15.Flag.Ordered
