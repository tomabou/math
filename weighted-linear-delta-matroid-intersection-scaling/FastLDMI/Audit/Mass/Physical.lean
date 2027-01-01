import FastLDMI.Audit.Mass.Install
import FastLDMI.Audit.Mass.Low
import FastLDMI.Audit.Mass.Sprint
import FastLDMI.Audit.Mass.Convoy
import FastLDMI.Audit.Mass.Tiny
import FastLDMI.Global.Join.Static

/-! # Fitting the physical price bounds to the installed arithmetic -/

namespace FastLDMI.Audit.Mass
open Global Gliding Distance Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.Code
  Tier.Emit
noncomputable section

set_option maxHeartbeats 410000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3700

theorem physical : Physical := by
  intro ε a K _ _ m i N u D data h e f k lower unit high bank
  refine ⟨bank,high,?_,?_⟩
  · change Moves (e.lower.complete e.unit) data (List.finRange m) N
    rw [lower,unit]
    have d := Convoy.dimensions h
    have l := d.len
    have b := h.size.cover
    have w : ∀ e, e ∈ List.finRange m := by simp
    let seed := Global.terminal h.vertex_pos i
    constructor
    · intro A α B Z y₀ f z₀ F σ x E d u
      exact low (N:=N) a.fleet seed (by omega) w
    · intro A α B Z y₀ x G F σ y E H d
      exact sprint (N:=N) a.fleet seed h.size.pos (by omega) w
    · intro A α B Z y₀ f F σ x E t u
      exact advance a.fleet d.sites l seed b w
  intro B Z
  have r := a.ready (K:=K) h
  obtain ⟨s,t,j⟩ := a.fuel_bounds N
  have room : Fintype.card (Fin i) + Fintype.card (Fin i) ≤ Fintype.card (Term m i) := by
    simpa only [Term,Fintype.card_fin] using h.labels
  intro A α y f s₀ o C F
  exact Mass.prices r (Gliding.Weak.supply N a.fleet)
    (External.available a.valid s t j data.M 4) (ratio_ok N) room
    (Gliding.Numeral.strong (twice B) Z)


end
end FastLDMI.Audit.Mass
