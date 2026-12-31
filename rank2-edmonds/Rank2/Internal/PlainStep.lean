import Rank2.Internal.PlainChain

/-! Introduce independent variables one at a time. No appeal to
genericity of an order, splitting, or representative choice is used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Plain
open Pencil Transfer Bridge
open Rank2.Prime (H gap clean Edge Silent)
open scoped Matrix
variable {m : ℕ} {K L : Type} [Field K] [Field L]
  {a : Left m K} {b : Right m K} {C : Mid m K}
  {s w : Support m} {i j k : Fin m}
  {W Z : Cells m K} {D : Cells m L}
  {A : Left m L} {B : Mid m L} {d : Right m L}

theorem lifted_clean (f : K →+* L) (W : Cells m K) :
    clean (Pulse.lift f W) = Pulse.lift f (clean W) := by
  funext i j
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Pulse.lift,delta]

theorem Core.silent (h : Core a C b) : Silent (clean (Rect.normal a C b)) (Support.all m) :=
  Rank2.Prime.silent h.zero.local_conditions h.active h.zero

theorem Step.back (hs : Step a C b A B d k) (h : Core a C b)
    (ha : Active A d (Support.all m)) (hh : Pulse.Rigid (clean (Rect.normal A B d))) :
    Pulse.Rigid (clean (Rect.normal a C b)) := by
  obtain ⟨⟨f,x,S,hr,rfl,rfl,rfl⟩,he⟩ := hs
  have hv := h.zero.extend_shift le_rfl f (global _) hr 0
  have hf := h.zero.local_conditions.framed h.active
  have hz := (Rank2.Prime.standard (hf.map f) (Pulse.lift_vanishes f h.zero).local_conditions)
  have ht := (Pulse.pair (hf.map f) hr (hv.local_conditions.framed ha) hz hh.standard).2
  rw [Pulse.lift_cells,lifted_clean] at ht
  have er := reverse hh ht (Pulse.lift_silent f h.silent) ((Pulse.of_lift _ _).trans he)
    (h.outside.mono (Pulse.to_lift _ _))
  apply hh.drop ((Pulse.lift_edge f _).symm.trans er)
  · exact h.silent
  exact (marked _).mpr h.mark

def mask (p : Finset (Fin m)) : Support m := fun i => decide (i ∈ p)

theorem shift (p : Finset (Fin m)) (hk : k ∉ p) :
    disp (mask (insert k p)) (0 : Fin m → K) =
    disp (mask p) (0 : Fin m → K) + spike k (disp (mask (insert k p)) (0 : Fin m → K) k) := by
  funext i
  by_cases h : i = k
  · subst i; simp [spike_apply,disp,variableAt,mask,hk]
  simp [spike_apply,disp,variableAt,mask,h]

theorem Core.up (h : Core a C b) (p : Finset (Fin m)) (hk : k ∉ p) :
    Step (left a C (mask p)) (mid C (mask p)) (right C b (mask p))
      (left a C (mask (insert k p))) (mid C (mask (insert k p)))
      (right C b (mask (insert k p))) k := by
  refine ⟨?_,monotone h.zero h.active (show mask p ≤ mask (insert k p) by
    intro i; simp [mask]; intro hi; simp [hi])⟩
  have hr := regular_base C (mask p)
  have hq := regular_base C (mask (insert k p))
  rw [shift p hk,scales_add] at hq
  have hs := of_regular (after_regular hr hq.regular)
  refine ⟨RingHom.id _,_,_,hs,?_⟩
  have eq := (hr.compose hs).res_eq.symm.trans hq.res_eq
  change moveL (mid C (mask p)) _ (left a C (mask p)) = _ ∧
    advance (mid C (mask p)) _ = _ ∧ moveR (mid C (mask p)) _ (right C b (mask p)) = _
  unfold left mid right
  rw [moveL_compose,advance_compose,moveR_compose,eq]
  exact ⟨rfl,rfl,rfl⟩

theorem Core.start (h : Core a C b) (k : Fin m) :
    Step a C b (left a C (mask ∅)) (mid C (mask ∅)) (right C b (mask ∅)) k := by
  refine ⟨?_,initial h.zero h.active _⟩
  refine ⟨liftHom m K,0,_,?_,rfl,rfl,rfl⟩
  rw [spike_zero,←show disp (mask ∅) (0 : Fin m → K) = 0 by
    funext i; simp [disp,variableAt,mask]]
  exact regular_base C _

theorem Core.iterate (h : Core a C b) (hp : Expose.Preserve) (p : Finset (Fin m)) :
    Core (left a C (mask p)) (mid C (mask p)) (right C b (mask p)) ∧
      (Pulse.Rigid (top a C b (mask p)) → Pulse.Rigid (clean (Rect.normal a C b))) := by
  induction p using Finset.induction_on with
  | empty =>
    have ht := h.start ⟨0,by have := h.size; omega⟩
    have ha := generic_active h.zero.local_conditions h.active (mask ∅)
    exact ⟨ht.core hp h ha,ht.back h ha⟩
  | @insert k p hk ih =>
    have ht := h.up p hk
    have ha := generic_active h.zero.local_conditions h.active (mask (insert k p))
    exact ⟨ht.core hp ih.1 ha,fun e => ih.2 (ht.back ih.1 ha e)⟩

def Quiet (a : Left m K) (C : Mid m K) (b : Right m K) :=
  ∀ {L : Type} [Field L] (f : K →+* L) {x : Fin m → L} {S : Mid m L},
    Resolves (C.map f) (scales x) S → ∀ i j, hit a C b i j = 0 →
      Expose.moved (a.map f) (C.map f) (b.map f) S i j = 0

theorem quiet (a : Left m K) (C : Mid m K) (b : Right m K) :
    Quiet (left a C (Support.all m)) (mid C (Support.all m)) (right C b (Support.all m)) := by
  intro L _ f x S hr i j h
  unfold mid at hr
  rw [advance_map] at hr
  have he := resolves_map (regular_base C (Support.all m)) f
  rw [scales_map] at he
  have hh := he.compose hr
  rw [←scales_add] at hh
  unfold Expose.moved left mid right
  rw [moveL_map,moveR_map,advance_map,moveL_compose,advance_compose,moveR_compose]
  exact signal_special (f := f.comp (liftHom m K)) (global _) hh h

def FrozenRoot : Prop :=
  ∀ {m : ℕ} {K : Type} [Field K] {a : Left m K} {b : Right m K} {C : Mid m K}
    {x y r : Fin m}, Core a C b → Quiet a C b →
      Cut.Roots (Rect.normal a C b) x y r →
      Naji.Prime (Edge (clean (Rect.normal a C b)))

theorem Core.rigid (h : Core a C b) (hp : Expose.Preserve)
    (hg : Expose.Generic) (hr : FrozenRoot) :
    Pulse.Rigid (clean (Rect.normal a C b)) := by
  have e := h.iterate hp Finset.univ
  rw [show mask (Finset.univ : Finset (Fin m)) = Support.all m by
    funext i; simp [mask,Support.all]] at e
  obtain ⟨g,he⟩ := e
  have hf : Expose.Frozen (left a C (Support.all m)) (mid C (Support.all m)) (right C b (Support.all m)) := frozen h.zero h.active
  apply he
  refine ⟨g.silent,?_,(marked _).mpr g.mark⟩
  rcases hg g.size g.zero g.zero.local_conditions g.active g.atomic g.linked g.mark hf with
      ⟨k,_,zero⟩ | ⟨x,y,r,hg⟩
  · obtain ⟨i,j,hi,hj,hh⟩ := g.outside k
    exact (((clean_edge _ _ _).mp hh) (zero _ _ hi hj)).elim
  exact hr g (quiet _ _ _) hg

end Rank2.Internal.Plain
