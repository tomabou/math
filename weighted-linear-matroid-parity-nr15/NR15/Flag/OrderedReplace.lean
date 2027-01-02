import NR15.Flag.OrderedQuery

/-! Simultaneous triangular changes, also when the priority order
of tests is only partially exposed. -/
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

theorem Leads.flip (h : Leads P x y) : Leads P y x := by
  obtain ⟨t,u,n⟩ := h
  refine ⟨t⁻¹,inv_ne_zero u,?_⟩
  simpa only [smul_sub,inv_smul_smul₀ u,neg_sub] using P.neg_mem (P.smul_mem t⁻¹ n)

def Switch (F : Type) [Field F] [Module F V] (w v : I → V) (rank : I → ℕ) :=
  ∀ i, Leads (high F w rank i) (w i) (v i)

namespace Switch
variable [Finite I] (a : Switch F w v rank)
include a

theorem generate (S : Set I) (up : ∀ i ∈ S, ∀ j, rank i < rank j → j ∈ S) :
    span F (w '' S) = span F (v '' S) := by
  let _ := Fintype.ofFinite I
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,m,rfl⟩
    by_contra n
    let s := univ.filter (fun i => i ∈ S ∧ w i ∉ span F (v '' S))
    obtain ⟨j,h,r⟩ := exists_max_image s rank ⟨i,mem_filter.mpr ⟨mem_univ _,m,n⟩⟩
    obtain ⟨b,k⟩ := (mem_filter.mp h).2
    apply k
    apply ((a _).eq ?_).mpr (subset_span (show v j ∈ v '' S from ⟨j,b,rfl⟩))
    apply span_le.mpr
    rintro _ ⟨l,u,rfl⟩
    by_contra t
    exact not_lt_of_ge (r l (mem_filter.mpr ⟨mem_univ _,up j b l u,t⟩)) u
  apply span_le.mpr
  rintro _ ⟨i,m,rfl⟩
  exact ((a i).eq (span_mono (Set.image_mono (fun j h => up i m j h)))).mp
    (subset_span ⟨_,m,rfl⟩)

theorem same (i : I) : high F w rank i = high F v rank i :=
  a.generate _ (fun _ u _ t => lt_trans u t)

theorem independent (inj : Function.Injective rank) (free : LinearIndependent F w) :
    LinearIndependent F v := by
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : LinearIndepOn F v s := by
    induction s using Finset.induction_on_min_value rank with
    | empty => simp
    | insert i s ni mx ih =>
      rw [Finset.coe_insert]
      apply ih.insert
      intro h
      have b : v i ∈ high F v rank i :=
        span_mono (Set.image_mono (fun j d =>
          (mx j d).lt_of_ne (fun e => ni ((inj e).symm ▸ (show j ∈ s from d))))) h
      rw [← a.same] at b
      apply linearIndependent_iff_notMem_span.mp free i
      apply span_mono _ (((a i).eq le_rfl).mpr b)
      exact Set.image_mono fun j p => ⟨Set.mem_univ _,fun e =>
        (show rank i < rank j from p).ne (congrArg rank e.symm)⟩
  simpa using aux univ

end Switch

theorem Trace.replace [Finite I] (a : Trace F ord raw src w rank) (s : Switch F w v rank) :
    Trace F ord raw src v rank := by
  refine ⟨s.independent a.sorted a.indep,a.sorted,?_,?_,?_⟩
  · intro i
    rw [← s.same]
    exact (a.leading _).trans (s i)
  · intro i t p n
    rw [← s.same]
    exact a.upper _ _ p n
  intro t
  have h := s.generate Set.univ (fun _ _ _ _ => Set.mem_univ _)
  simp only [Set.image_univ] at h
  rw [← h]
  exact a.full t

theorem Trace.vanish (a : Trace F ord raw src w rank)
    (h : ∀ e : Dual F V, Quiet w rank i e → e (w i) ≠ 0 → e x = 0) :
    x ∈ high F w rank i := by
  by_contra n
  obtain ⟨e,t,u⟩ := outside n
  obtain ⟨f,v,z⟩ := outside (mt ((a.leading i).eq le_rfl).mpr (a.fresh i))
  have p : Quiet w rank i e := fun j q => u _ (subset_span ⟨j,q,rfl⟩)
  have r : Quiet w rank i f := fun j q => z _ (subset_span ⟨j,q,rfl⟩)
  have m : e (w i) = 0 := by_contradiction fun l => t (h _ p l)
  have y : f x = 0 := h _ r v
  have g : Quiet w rank i (e+f) := fun j q => by simp [p _ q,r _ q]
  exact t (by simpa [y] using h _ g (by simpa [m] using v))

end NR15.Flag.Ordered
