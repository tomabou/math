import FastLDMI.DTree.Force
import FastLDMI.Tier.Route.Fees

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

/-! # Restriction of one opening to u physical slice -/

structure Warp (s : Traverse.Entry V K) (ρ : W → V) (o h : W) : Prop where
  span : Span (fun i => i ∈ s.item.scope) ρ
  first : ρ o = s.origin
  last : ρ h = s.item.hub

def arrow (s : Traverse.Entry V K) (ρ : W → V) (o h : W) : Packet W K :=
  match s.frame with
  | none => ⟨o,h,1,0⟩
  | some v => (v.collect s.item.hub).pack ρ o h

omit [Fintype V] [Fintype W] in
@[simp] theorem arrow_hub (s : Traverse.Entry V K) (ρ : W → V) (o h : W) :
    (arrow s ρ o h).hub = h := by unfold arrow; split <;> rfl

omit [Fintype V] [Fintype W] in
@[simp] theorem arrow_origin (s : Traverse.Entry V K) (ρ : W → V) (o h : W) :
    (arrow s ρ o h).initial = o := by unfold arrow; split <;> rfl

namespace Warp
variable (w : Warp s ρ o h)
include w

omit [Fintype V] [Fintype W] [DecidableEq W] [Field K] [DecidableEq V] in
theorem arg (e : V ≃ Fin m) : Span (Trial.region e s) (e ∘ ρ) := by
  refine ⟨e.injective.comp w.span.inj,fun i => ?_,?_⟩
  · simpa [Trial.region] using (show ρ i ∈ s.item.scope from w.span.mem i)
  intro k p
  obtain ⟨i,q⟩ := w.span.fill _ p
  exact ⟨i,by simp [q]⟩

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem deck (u : Good s) : Span (s.deck.part s.item.hub) ρ :=
  ⟨w.span.inj,fun i => (u.group _).mpr (w.span.mem i),fun i p =>
    w.span.fill i ((u.group i).mp p)⟩

variable (u : Route.Step policy x s y)
include u

omit [Fintype W] [DecidableEq W] in
theorem outer : Span (y.part s.item.hub) ρ :=
  ⟨w.span.inj,fun i => (u.scope _).mp (w.span.mem i),fun i p =>
    w.span.fill i ((u.scope i).mpr p)⟩

omit [Fintype W] [DecidableEq W] in
theorem prices : x.q ∘ ρ = s.item.low.q ∘ ρ :=
  funext fun i => (u.inside (w.span.mem i)).2

omit [Fintype W] [DecidableEq W] in
theorem center (v : s.frame = none) : o = h :=
  w.span.inj (w.first.trans ((u.same_origin v).trans w.last.symm))

theorem valid : (arrow s ρ o h).Valid (s.item.low.q ∘ ρ) := by
  unfold arrow
  cases p : s.frame with
  | some v =>
    obtain ⟨_,_,_,_,_,j⟩ := u.good.receipt v p
    rw [← (u.frame p).1]
    exact j.linked.valid (w.deck u.good) o h (w.first.trans (u.frame p).2.symm) w.last
  | none =>
    exact ⟨⟨by simp,Respects.one _,rfl⟩,⟨fun _ => rfl,fun _ _ => (neg_zero).symm⟩,
      fun _ _ t => (t rfl).elim⟩

omit u [Fintype V] [Fintype W] in
theorem debit : (arrow s ρ o h).offset (s.item.low.q ∘ ρ) = Route.debit s := by
  simp only [Route.debit,Packet.offset,Packet.source,arrow_origin,arrow_hub,Function.comp_apply,
    flipPrice,mem_singleton,w.first,w.last]
  simp only [← w.first,← w.last,w.span.inj.eq_iff]

theorem grow (e : V ≃ Fin m) :
    y.q ∘ ρ = Polar.grow ((arrow s ρ o h).target (s.item.low.q ∘ ρ)) h s.item.len := by
  ext j
  have p := congrFun (u.upper_eq e) ((e ∘ ρ) j)
  rw [Sectional.raised,Sectional.extend_eq ((w.arg e).mem j),u.flipped] at p
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Polar.grow,flipPrice,mem_singleton,
    e.injective.eq_iff,← w.last,← w.first,w.span.inj.eq_iff,
    (u.inside (w.span.mem j)).2] at p
  simpa only [Function.comp_apply,Polar.grow,Packet.target,Packet.source,flipPrice,
    mem_singleton,arrow_origin,arrow_hub] using p

end Warp

end
end FastLDMI.DTree
