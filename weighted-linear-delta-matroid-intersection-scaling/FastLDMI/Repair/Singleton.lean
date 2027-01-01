import FastLDMI.Repair.Reserve

/-! # Prices and swaps at isolated coordinates -/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI
open Polar Bundle
noncomputable section
variable {V K U : Type} [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]

namespace Polar.Table

def optional (K : Type) [Field K] (q : U → ℤ) : Table U K :=
  ⟨fun _ => True,cost q,q,1⟩

theorem optional_safe (K : Type) [Field K] (q : U → ℤ) : (optional K q).Safe := by
  refine ⟨(Preserves.one q).toIso,fun J _ => ?_⟩
  simpa [state,cap,optional,score_eq] using Layer.under (coord_layer (K:=K) J q)

theorem optional_up (K : Type) [Field K] (q : U → ℤ) (D : Finset U) :
    Up (optional K q) (optional K (flipPrice q D)) D (turn K D) True := by
  refine ⟨⟨fun _ => Iff.rfl,fun J _ => ?_,by simp [optional]⟩,
    ModSlide.of_preserves (turn_preserves K q D),fun _ => trivial⟩
  change 2 * ∑ i ∈ J ∆ D, change D q i - ∑ i, flipPrice q D i = _
  have f : D ∆ (J ∆ D) = J := by ext; simp only [mem_symmDiff]; tauto
  rw [sum_change,f,flip_sum]
  simp only [cap,optional,cost]; omega

theorem Up.law {D : Finset U} {S T S' T' : Table U K} {R : Change U K} {X : Prop}
    (u : Up S T D R X) (a : S'.SameLaw S) (b : T'.SameLaw T) :
    Up S' T' D R X := by
  refine ⟨⟨fun J => (b.legal _).trans ((u.rel.inputs J).trans (a.legal J).symm),
    fun J p => ?_,by rw [a.map,b.map,u.rel.coord]⟩,?_,?_⟩
  · have k := (a.legal _).mp p
    rw [b.cap ((b.legal _).mpr ((u.rel.inputs _).mpr k)),a.cap p,u.rel.cap _ k]
  · rw [a.price,b.price]; exact u.approx
  rw [a.price,b.price]; exact u.finish

end Polar.Table

namespace Arbor
variable {P : Input V K} {C : V → Prop} {h : V} {e : U → V}
  {q : V → ℤ} {L : Matrix V V K}

theorem OrdinaryPoint.reserve (y : OrdinaryPoint P C h L) (s : Span C e)
    (b : Alt P.mat) (q : V → ℤ) : P.reserve e q L = Table.optional K (q ∘ e) := by
  have a : P.toll q ∘ e = q ∘ e := funext fun i => by
    simp [Input.toll,y.val s,y.fixed]
  have t : P.sealedSet e = fun _ => True := by
    ext J; simp only [iff_true]
    exact fun i p => ⟨i,p,by rw [y.val s,y.fixed]⟩
  have z := (y.law s b q).map
  rw [Input.reserve,t,a]
  exact congrArg (Table.mk _ _ (q ∘ e)) z

theorem Face.reserve_safe (y : Face P C h q L) (s : Span C e) (b : Alt P.mat) :
    (P.reserve e q L).Safe := by
  by_cases t : P.mate h = h
  · have m : OrdinaryPoint P C h L :=
      ⟨fun i => ⟨fun w => (y.isolated _ y.center t _ w).symm,fun k => k.symm ▸ y.center⟩,t,
        y.point t⟩
    rw [m.reserve s b]; exact Table.optional_safe .. 
  have a : ∀ i, C i → P.mate i ≠ i := by
    intro i p u
    have e := y.isolated _ p u _ y.center
    exact t (by rw [← e,u])
  obtain ⟨k,z⟩ := s.fill _ y.center
  rw [Input.reserve_eq s a]
  exact (y.good s k z).toSafe

end Arbor
end
end FastLDMI
