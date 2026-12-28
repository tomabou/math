import GMP.Time.Search.Prefix

/-!
# Amortization of the verified synchronous driver

The potential may cover future activations, small-to-large moves,
arc propagation and outstanding sort charges. A complete round needs
only a fixed daily allowance in addition to that potential.
-/

namespace GMP.Search.Ordered.Rounds

open UMP.HI

variable {Q X Y V S : Type} {E : Rounds Q X Y V}
  {m : Model S V} {P : S → Prop} (R : Realization E m P)

/-- Local inequalities for one entry, one visit to a queue, and the
transition between phases. The costs are the projections of the runs,
never independently supplied measurements. -/
structure Prices (credit : Q → ℕ) (allow : ℕ) : Prop where
  enter : ∀ ⦃k q⦄, R.before k q → m.Ready P k (R.view q) →
    (E.enter (k,q)).2 + credit (E.enter (k,q)).1 ≤ credit q + allow
  lower : ∀ k, E.lower.Pays (fun q => R.lower k q ∧ m.Ready P k (R.view q)) credit allow
  bridge : ∀ ⦃k q⦄, R.lower k q → m.Grown P k (R.view q) →
    (E.bridge q).2 + credit (E.bridge q).1 ≤ credit q + allow
  upper : ∀ k, E.upper.Pays (fun q => R.upper k q ∧ m.Grown P k (R.view q)) credit allow

namespace Prices

variable {R} {credit : Q → ℕ} {allow k : ℕ} {q : Q} (p : Prices R credit allow)

include p

theorem lower_bound (ok : R.before k q) (r : m.Ready P k (R.view q)) :
    (E.enter (k,q)).2 + (E.lowerStep m k q).2 + credit (E.lowerStep m k q).1.1 ≤
      credit q + 2*allow := by
  obtain ⟨same,ready⟩ := R.enter ok r
  have call : m.Ready P k (R.view (E.enter (k,q)).1) := same.symm ▸ r
  have work := (p.lower k).cost (m.width*m.inputs+1) (q := (E.enter (k,q)).1) ⟨ready,call⟩
  have entry := p.enter ok r
  unfold lowerStep
  omega

theorem upper_bound (ok : R.lower k q) (r : m.Grown P k (R.view q)) :
    (E.bridge q).2 + (E.upperStep m k q).2 + credit (E.upperStep m k q).1.1 ≤
      credit q + 2*allow := by
  obtain ⟨same,ready⟩ := R.bridge ok r
  have call : m.Grown P k (R.view (E.bridge q).1) := same.symm ▸ r
  have work := (p.upper k).cost ((k+1)*(m.width*m.width)+1)
    (q := (E.bridge q).1) ⟨ready,call⟩
  have entry := p.bridge ok r
  unfold upperStep
  omega

theorem round_bound (ok : R.before k q) (r : m.Ready P k (R.view q)) :
    let z := E.round ((k,m.width,m.inputs),q)
    z.2 + credit z.1.1 ≤ credit q + 4*allow + 24 := by
  have lower := p.lower_bound ok r
  cases done : (E.lowerStep m k q).1.2.1 with
  | true =>
    rw [E.return_eq m done]
    dsimp only
    omega
  | false =>
    have upper := p.upper_bound (R.lowerStep_spec ok r).2 (R.grown ok r done)
    rw [E.continue_eq m done]
    dsimp only
    omega

theorem segment_bound (n : ℕ) (tag : HitMark V) (ok : R.before k q)
    (r : m.Ready P k (R.view q)) :
    let z := E.segment m k n q tag
    z.2 + credit z.1.1 ≤ credit q + 1 + n*(4*allow+27) := by
  induction n generalizing k q tag with
  | zero => simp [segment_zero,Nat.add_comm]
  | succ n ih =>
    have e := p.round_bound ok r
    dsimp only at e
    cases hit : (E.round ((k,m.width,m.inputs),q)).1.2.1 with
    | true =>
      rw [E.segment_hit m k n q tag hit]
      dsimp only
      rw [Nat.succ_mul]
      omega
    | false =>
      obtain ⟨valid,ready⟩ := (R.round_spec ok r).2 hit
      have tail := ih (E.round ((k,m.width,m.inputs),q)).1.2 valid ready
      rw [E.segment_next m k n q tag hit]
      dsimp only at tail ⊢
      rw [Nat.succ_mul]
      omega

theorem run_bound (n : ℕ) (ok : R.before 0 q) (r : m.Ready P 0 (R.view q)) :
    (E.run (n,(m.width,m.inputs),q)).2 ≤ credit q + 1 + n*(4*allow+27) :=
  (Nat.le_add_right _ _).trans (p.segment_bound n E.lower.miss ok r)

/-- The same checked procedure returns the exact ordered HI result
and incurs the stated scalar-operation bound at any requested prefix. -/
theorem checked_prefix {F : Type} [Field F] [DecidableEq F] (syntaxOK : E.Checked F)
    (n : ℕ) (ok : R.before 0 q) (r : m.Ready P 0 (R.view q)) :
    let z := (E.routine F syntaxOK).run (n,(m.width,m.inputs),q)
    observe R.view (Device.decode z.1) = m.rounds n (R.view q) ∧
      z.2 ≤ credit q + 1 + n*(4*allow+27) :=
  ⟨R.run_spec n ok r,p.run_bound n ok r⟩

end Prices
end GMP.Search.Ordered.Rounds
