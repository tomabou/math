import FastLDMI.Audit.DigitSteps.Schedule

/-! # Proved facts on a complete driver log -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


open Driver
variable {X S : Type} {P : Routines X S m}
  {x : X} {s : S} {n W t : Nat} {c : Fin m → Int} {l : Log P}

/-- A derived invariant only. It supplies no control information. -/
structure Observed (n W : Nat) (l : Log P) : Prop where
  order : ∃ k ≤ horizon n W, events l = .first :: rounds k
  exact : ∀ {a : Int}, Block.unit (.half a) ∈ l →
    0 < a ∧ a.natAbs ≤ Shield.width n W ∧ a = a/2 + a/2

theorem observed (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    (run : execute (program P) (x,n,c) s l) :
    Observed n W l :=
  ⟨schedule hn hc run,fun {_} => exact_half hn hc run⟩

theorem checked_observed (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Shield.checked n W c P (x,n,c) s t ↔
      ∃ l, execute (program P) (x,n,c) s l ∧ Observed n W l ∧ ticks l = t := by
  rw [checked_iff hn hc]
  exact ⟨fun ⟨l,e,q⟩ => ⟨l,e,observed hn hc e,q⟩,fun ⟨l,e,_,q⟩ => ⟨l,e,q⟩⟩

end FastLDMI.Scaling.DigitSteps
