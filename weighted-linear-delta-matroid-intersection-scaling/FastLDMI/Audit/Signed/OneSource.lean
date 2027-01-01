import FastLDMI.Audit.Signed.Trajectory

/-!
# A simultaneous certificate for charge, output and dual magnitudes

The incoming bound is a maximum on the actual stored records, never
an additional promise by the caller. The estimate is local to one
weighted one-source call. No uniform global bit bound is assumed.
-/
open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Polar Bundle Arbor Global TS2 TS2.Recursive

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {x : Store (Space m) K} {L : Matrix (Space m) (Space m) K}
    {S : Chart (Nodes m) (Fin m) K} {Q : PairTable m K}
    {d : Axis (Space m)} {β : MM.Bank} {γ ε : ℝ} {N : ℕ}
    {α : Labels m → K}

theorem Registers.total {M s c l u : ℤ} (h : Registers M s c l u) :
    0 ≤ u ∧ l+u+u ≤ 12*M+2 := by
  have a := h.start_range
  have b := h.bound
  omega

theorem final_box (a : Alt S.mat) (f : Arbor.Forest (plant S) All x L)
    (q : Localized Q) (v : Gliding.Flight.Fleet β ε γ) (e : d.len ≤ N)
    (α : Labels m → K) :
    Box (TS2.Launch.run d β x Q α).val.q (12*(d.len*peak x)+2) := by
  have k := (limits d Q α a f (at_peak x)).total
  have h := journey k.1 (initial_box x _) (trajectory a f q v e α)
  exact fun i => (h i).trans k.2

theorem oneSource
    (safe : Gauge.Safe (Tier.plain (Launch.first S (Q *ᵥ α))) (Launch.main m))
    (a : Alt S.mat) (f : Arbor.Forest (plant S) All x L)
    (q : Localized Q) (v : Gliding.Flight.Fleet β ε γ) (e : d.len ≤ N) :
    (TS2.Launch.run d β x Q α).Ensures
      (fun y => Launch.Cert S (Q *ᵥ α) y ∧ Box y.q (12*(d.len*peak x)+2))
      (Launch.price γ ε N d.len) := by
  obtain ⟨correct,price⟩ := TS2.Launch.run_ok safe a f q v e
  exact ⟨⟨correct,final_box a f q v e α⟩,price⟩

end FastLDMI.Audit.Signed
