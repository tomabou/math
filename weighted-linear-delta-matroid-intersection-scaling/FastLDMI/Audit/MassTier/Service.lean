import FastLDMI.Audit.MassTier.Replay
import FastLDMI.Tier.Service.Run

/-! # Mass after a pivot and one complete opening service -/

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

/-- Keep the returned pair intact when passing the invariant from one
operation to the next. Only the snapshot in its second component contributes. -/
structure Conserved (u : Store (Axes T I) K) (a : Finset T × Snapshot T I K) : Prop where
  eq : mass a.2.tree.q = mass u.q

theorem projected (a₀ : Axis T) (b₀ : Axis I) (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len)
    (y : Seat A c U p w P u₀.toBed M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁)
    (q : z₀.stage 0 = x) (z : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y)
    {v : Finset T × Finset (Fin r.len)} (s : Proposal z₀ j.axis u₀.B v.1 v.2) :
    Conserved u₀ (Service.pivot a₀ b₀ r h.installation.pos g₀ mode H c p w x j v).val := by
  subst x
  rcases v with ⟨t,J⟩
  change Proposal z₀ j.axis u₀.B t J at s
  have g := Reform.geometry e d.bound
  have u := Install.run_spec a₀ b₀ s h.installation z o y e.material g mode
  have k := u.post (W:=fun f => Conserved u₀ (t,f)) (fun _ j => ⟨installed j z o⟩)
  rewrite [Service.pivot_val]
  exact k.1

theorem continued (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len)
    (s : Solves pick a₀ b₀ r policy tax)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (goal : want = true → Success y)
    {report : Traverse.State (Axes T I) K × Stream.Report (Axes T I) K r.len}
    (e : Stream.Output r policy u₀ Y a b report.1 report.2 l d₁) :
    Conserved u₀ (Service.continueAt a₀ b₀ r h.installation.pos g₀ mode H pick want U p w
      ⟨c,Y,u₀⟩ report).val := by
  rcases report with ⟨x,j⟩
  change Stream.Output r policy u₀ Y a b x j l d₁ at e
  obtain ⟨z,q,m,o⟩ := Replay.coordinates e
  have u := m.trans (congrArg Route.roots q.symm)
  have g := (s y v n goal e z q u o).1
  simp only [Service.continueAt,bind_val,Pulse.fst,Pulse.snd,ref_val]
  exact projected a₀ b₀ mode h d y e q u o (v:=(pick a₀ b₀ r want U ⟨c,Y,u₀⟩ x j).val) g.2.2.2

theorem service (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len)
    (s : Solves pick a₀ b₀ r policy tax)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (ledger : Inventory.Account policy.threshold Y All a b)
    (goal : want = true → Success y) :
    Conserved u₀ (Service.run a₀ b₀ r h.installation.pos g₀ mode H pick policy want U p w
      ⟨c,Y,u₀⟩).val := by
  obtain ⟨_,_,e,_⟩ := Stream.expand_spec r d.depth v ledger d.bound h.opening
  simp only [Service.run,bind_val,ref_val]
  exact continued mode h d s n y v goal (report:=(Stream.expand r g₀.menu H policy u₀ Y).val) e

end
end FastLDMI.Audit.Mass
