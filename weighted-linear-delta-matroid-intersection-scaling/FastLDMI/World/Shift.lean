import FastLDMI.World.Toll

/-! # A transition between two sets of locations -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Motion
noncomputable section
variable {V R S K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {x : Store V K} {L : Matrix V V K}
  {t : Finset V} {p : Decision V K} {u : ℤ}
  {g : V → R} {f : R → R → ℤ} {h : V → S} {s : S → S → ℤ} {a : V → ℤ}

structure Retreat (g : V → R) (f : R → R → ℤ) (h : V → S) (s : S → S → ℤ)
    (a : V → ℤ) (u : ℤ) (t : Finset V) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  live : ∀ i j, j ∈ t → g j = g i → u ≤ a i
  distance : ∀ i j, g i ≠ g j → s (h i) (h j) + a i + a j ≤ f (g i) (g j)
  same : ∀ ⦃i j⦄, g i = g j → h i = h j
  zero : ∀ i, s (h i) (h i) = 0

namespace Change
variable (z : Arbor.Change P x L p u) (sc : Scope x.m g t p)
    (ret : Retreat g f h s a u t)
include z sc ret

theorem limit (i : V) : x.q i ≤ p.next x.m x.q u i + a i := by
  rw [Decision.next]
  have w := ret.nonneg i
  have y := z.time.positive
  rcases p.options x.m i with b|b|b
  · have v : p.mode i ≠ .off := fun n => by have := (p.step_zero x.m i).mpr n; omega
    obtain ⟨j,r,n⟩ := sc.live v
    have := ret.live i j r n
    rw [b,mul_neg_one]; omega
  · rw [b,mul_zero]; omega
  · rw [b,mul_one]; omega

theorem temporary (j : Placed g f x.toBed) : Placed h s (stage P.mate x p u).toBed := by
  constructor
  · intro i; apply ret.same
    change g (rename x p i) = _
    rw [← sc.group (rename x p i),z.rename_group,sc.group]
  intro i k n
  change p.outer x.B i k ≠ 0 at n
  by_cases y : g i = g k
  · rw [ret.same y,ret.zero]
    change 0 ≤ p.next x.m x.q u i + p.next x.m x.q u k
    have := z.time.price n
    rw [Pi.neg_apply] at this; omega
  refine j.price.transfer (A := p.back) ?_ ?_ ret.distance y (p.outside n).2
  · intro l m b
    rw [← sc.group l,z.consistent.localBack b,sc.group]
  intro l m b
  obtain ⟨_,_,w⟩ := z.plan
  rw [w.graded.entry b]
  exact z.limit sc ret m

theorem placed (j : Placed g f x.toBed) : Placed h s (Arbor.advance P.mate x p u).toBed :=
  z.pending.inherit_place (z.temporary sc ret j) ret.zero

end Change

theorem Scope.frozen (sc : Scope x.m g t p) {i : V} (n : ∀ j ∈ t, g j ≠ g i) :
    (advance P.mate x p u).q i = x.q i := by
  have y : p.mode i = .off := by
    by_contra v; obtain ⟨j,w,e⟩ := sc.live v; exact n _ w e
  change x.q i + u * p.step x.m i = _
  rw [(p.step_zero x.m i).mpr y,mul_zero,add_zero]

end
end FastLDMI.Arbor
