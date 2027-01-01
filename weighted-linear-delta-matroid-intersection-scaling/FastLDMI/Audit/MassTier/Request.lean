import FastLDMI.Audit.MassTier.Service
import FastLDMI.Tier.Request.Run

/-! # Partial openings use masked reports and the compact replay -/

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

theorem compact_pivot (a₀ : Axis T) (b₀ : Axis I)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Tier.Request.Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁) (o₁ : Focus.Sorted policy j.tape)
    (q : z₀.stage 0 = x) (z : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y)
    {w₀ : Finset T × Finset (Fin r.len)}
    (s₁ : DTree.Informs z₀ j.axis j.tape.length (pull j.axis w₀.2))
    (s : Proposal z₀ j.axis u₀.B w₀.1 w₀.2) :
    Conserved u₀ (Tier.Request.pivot a₀ b₀ r h.installation.pos g₀ policy H c p w x
      (Dues.masked policy r u₀.B j) w₀).val := by
  subst x
  rcases w₀ with ⟨t,J⟩
  change Proposal z₀ j.axis u₀.B t J at s
  change DTree.Informs z₀ j.axis j.tape.length (pull j.axis J) at s₁
  have g := Tier.Request.finish a₀ b₀ h d a₁ s₁ s y v e o₁ z o
  have k := g.post (W:=fun f => Conserved u₀ (t,f)) (fun _ j => ⟨installed j z o⟩)
  simp only [Tier.Request.pivot_val,Dues.masked]
  exact k.1

theorem compact_continue
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Tier.Request.Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s : DTree.Root.Proves pick a₀ b₀ r policy tax) (k : Tier.Request.Local pick)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (goal : want = true → Success y)
    {report : Traverse.State (Axes T I) K × Stream.Report (Axes T I) K r.len}
    (e : Stream.Output r policy u₀ Y a b report.1 j l d₁) (o₁ : Focus.Sorted policy j.tape)
    (mask : report.2 = Dues.masked policy r u₀.B j) :
    Conserved u₀ (Tier.Request.continueAt a₀ b₀ r h.installation.pos g₀ policy H pick want
      U p w ⟨c,Y,u₀⟩ report).val := by
  rcases report with ⟨x,j'⟩
  change Stream.Output r policy u₀ Y a b x j l d₁ at e
  change j' = Dues.masked policy r u₀.B j at mask
  subst j'
  obtain ⟨z,q,m,o⟩ := Replay.coordinates e
  have u := m.trans (congrArg Route.roots q.symm)
  have g := s y v n goal e z q u o
  dsimp only at g
  rw [← k a₀ b₀ r want U ⟨c,Y,u₀⟩ x j policy] at g
  simp only [Tier.Request.continueAt,bind_val,ref_val,Pulse.fst,Pulse.snd]
  exact compact_pivot a₀ b₀ h d a₁ y v e o₁ q u o
    (w₀:=(pick a₀ b₀ r want U ⟨c,Y,u₀⟩ x (Dues.masked policy r u₀.B j)).val) g.2.1 g.1.2.2.2

theorem request
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Tier.Request.Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s : DTree.Root.Proves pick a₀ b₀ r policy tax) (k : Tier.Request.Local pick)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (ledger : Inventory.Account policy.threshold Y All a b)
    (goal : want = true → Success y) :
    Conserved u₀ (Tier.Request.run a₀ b₀ r h.installation.pos g₀ policy H pick want U p w
      ⟨c,Y,u₀⟩).val := by
  obtain ⟨_,_,_,e,o,q,_⟩ := Dues.expand_spec r d.bound.depth v ledger d.limit h.opening
  simp only [Tier.Request.run,bind_val,ref_val]
  exact compact_continue h d a₁ s k n y v goal
    (report:=(Dues.expand r g₀.menu H policy u₀ Y).val) e o q

end
end FastLDMI.Audit.Mass
