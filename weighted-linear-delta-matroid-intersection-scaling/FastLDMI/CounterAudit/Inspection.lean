import FastLDMI.CounterAudit.Indices

/-! Use the actual installed width for scan setup, execution and report extraction. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Arms.Coordinates Audit.Sites
variable [DecidableEq V] [Field K] [DecidableEq K]

inductive InspectAt
    (p : Measured ((n : ℕ) × (Fin n → V) × Scan.Data (Fin n) K)) :
    ((n : ℕ) × Audit.Sites.Chart V K n) → ℕ → Prop
  | go {R y t r u} :
    u = indices p.result.1 →
    r = emitAll p.result.2.1 R y →
    Scan.Compute (localAxis p.result.1) p.result.2.2 R y t →
    InspectAt p ⟨p.result.1,r.result⟩
      (u.time + p.time + t + r.time + 10)

theorem inspect_iff {h : V → V} {B : Matrix V V K} {f : V → K}
    {l : List V} {C : Audit.Sites.Chart V K l.length} {j : ℕ} :
    InspectRows h B l f C j ↔ InspectAt (loadFrame h B f l) ⟨l.length,C⟩ j := by
  rw [loadFrame_ok]
  constructor
  · intro z
    cases z with
    | @go R y t p r e w q =>
      subst p
      exact .go (u:=⟨(localAxis l.length).indices,scanInit l.length⟩)
        (indices_ok _).symm w q
  intro z
  cases z with
  | @go R y t r u a w q =>
    rw [indices_ok] at a
    subst u
    exact .go rfl w q

end Sizes
end
end FastLDMI.CounterAudit
