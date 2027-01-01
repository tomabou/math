import FastLDMI.Audit.MassTier.Display
import FastLDMI.Tier.Maximum.Main

/-! # The dense maximum call preserves mass -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Sectional Numeric Scaling Tier.Traverse Pulse
open Tier.Rewrite Tier.Install Numeric.Dynamic Tier.Flux Tier.Service
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 1200

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  [DecidableEq K]
  {A : Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P : Tier.Book (Axes T I) K} {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K}
  {M : Polar.Change (Axes T I) K} {x : Traverse.State (Axes T I) K}
  {r : Axis (Axes T I)} {f : Snapshot T I K} {policy : Policy}
  {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff} {want : Bool}
  {j : Stream.Report (Axes T I) K r.len} {z₀ : Route.Locus policy j.events}
  {a b l d₁ H M₀ N₀ u' s' : ℕ} {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}

open Tier.Panel Tier.Tail
variable {γ : ℕ} {cfg : Solver T I K} {A' : Mat (Axes T I) K}
  {V : Type} {Z : Numeric.Tree T V} {α : I → ℤ} {y : Face T I K}

theorem maximal_selection (b : Maximum.Budget g₀ ε S₀ T₀ B₀ C₀ r.len N₀ M₀ u' γ)
    (a₀ : Axis T) (b₀ : Axis I)
    (s : Seat A c U p w P u₀.toBed M)
    {report : Traverse.State (Axes T I) K × Stream.Report (Axes T I) K r.len}
    (e : Stream.Output r (entire M₀) u₀ Y 0 0 report.1 report.2 a d₁) :
    Conserved u₀ (Maximum.complete a₀ b₀ r b.size.pos g₀ U p w ⟨c,Y,u₀⟩ u₀ report).val := by
  rcases report with ⟨x,j⟩
  change Stream.Output r (entire M₀) u₀ Y 0 0 x j a d₁ at e
  obtain ⟨Z,z,h,o⟩ := Replay.coordinates e
  rw [←z] at h
  have q := (Maximum.picker_ok b a₀ s e z h o).1
  have g := (Maximum.supply b).all
  simp only [Maximum.complete,bind_val,ref_val,Pulse.fst,Pulse.snd]
  exact projected a₀ b₀ .dense g.scale g.window s e z h o
    (v:=(Maximum.picker g₀ a₀ r b.size.pos U u₀ x j).val) q.choice

theorem execute_max (b : Maximum.Budget g₀ ε S₀ T₀ B₀ C₀ r.len N₀ M₀ u' γ)
    (a₀ : Axis T) (b₀ : Axis I)
    (s : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M) (a : EmptyOn Y All) :
    Conserved u₀ (Maximum.execute a₀ b₀ r b.size.pos g₀ M₀ U p w ⟨c,Y,u₀⟩).val := by
  have h := (Maximum.supply b).all
  obtain ⟨_,_,e,_⟩ := Stream.expand_spec r h.window.depth v (.free a) h.window.bound h.scale.opening
  simp only [Maximum.execute,bind_val,ref_val]
  exact maximal_selection b a₀ b₀ s
    (report:=(Stream.expand r g₀.menu r.len (entire M₀) u₀ Y).val) e

theorem maximum (b : Maximum.Budget cfg.fast ε S₀ T₀ B₀ C₀ cfg.both.len N₀ cfg.threshold u' γ)
    (a : Actual A α y f) (_v : Numeric.Valid A' α Z y) (c : Clean f) :
    mass (Maximum.run cfg α (display y f)).val.snap.tree.q = mass f.tree.q := by
  rcases f with ⟨i,Y,u⟩
  obtain ⟨P,L,s,z⟩ := a.forest
  have h : Conserved u (Maximum.invokeMaximum cfg α y ⟨i,Y,u⟩).val := by
    unfold Maximum.invokeMaximum
    exact execute_max b cfg.left cfg.right s z c
  exact h.applied (Maximum.run_val cfg α y ⟨i,Y,u⟩)

end
end FastLDMI.Audit.Mass
