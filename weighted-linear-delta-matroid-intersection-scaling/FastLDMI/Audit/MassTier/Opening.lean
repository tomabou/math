import FastLDMI.Audit.MassTier.Display
import FastLDMI.Audit.MassTier.Request
import FastLDMI.Tier.Tail.Release

/-! # The compact, full and unmarked openings -/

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

open Tier.Panel Tier.Tail
variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {A A' : Mat (Axes T I) K} {f g : Snapshot T I K} {x : Memory T I K}
  {R D N L H γ u₀ κ ρ : ℕ} {cfg : Solver T I K} {want : Bool}

theorem opened (s : Tail.Ready cfg N u₀ γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (w : Funded cfg γ N f)
    (e : H ≤ cfg.threshold) (g : want = true → ¬y.chart.stopped) :
    mass (openAt cfg α want H (display y f)).val.snap.tree.q = mass f.tree.q := by
  rcases f with ⟨i,Y,u⟩
  obtain ⟨_,_,_,_,_,p⟩ := s.certified
  obtain ⟨_,_,h,t⟩ := a.forest
  obtain ⟨_,_,paid,_⟩ := w.ledger.account
  have l : Tier.Request.Limit (Axes T I) (toDepth cfg.threshold H) H cfg.both.len :=
    ⟨rfl,e,(p.provision.partialOpen e).window⟩
  have scale := p.provision.size.thin p.provision.kernels
    (show H ≤ 2*cfg.threshold by omega)
  have m : Conserved u (Tail.query cfg α want H y ⟨i,Y,u⟩).val := by
    unfold Tail.query
    exact request scale l w.normal (p.prove _) s.local_pick a.available h t paid (want:=want)
      (fun q => (Service.success h (a.exact.change v) a.projects).mpr (g q))
  exact m.applied (Tail.open_val cfg α want H y ⟨i,Y,u⟩)

theorem released (s : Tail.Ready cfg N u₀ γ) (a : Actual A α y f)
    (w : Ledger cfg γ N f) :
    mass (cfg.full α false (display y f)).val.snap.tree.q = mass f.tree.q := by
  rcases f with ⟨i,Y,u⟩
  obtain ⟨_,_,_,_,_,p⟩ := s.certified
  obtain ⟨_,_,h,t⟩ := a.forest
  obtain ⟨_,_,paid,_⟩ := w.account
  have m : Conserved u (Panel.invocation cfg α false y ⟨i,Y,u⟩).val := by
    unfold Panel.invocation
    exact service .dense p.provision.all.scale p.provision.all.window
      (DTree.Root.Proves.solves (p.prove (entire cfg.threshold))) a.available h t paid
      (want:=false) (fun e => by contradiction)
  exact m.applied (Panel.full_val cfg α false y ⟨i,Y,u⟩)

theorem single (s : Tail.Ready cfg N u₀ γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (n : Clean f) :
    mass ((DTree.Admission.clean cfg).single α (display y f)).val.snap.tree.q = mass f.tree.q := by
  rcases f with ⟨i,Y,u⟩
  obtain ⟨_,_,_,_,_,p⟩ := s.certified
  simp only [Solver.single,bind_val,test_val]
  split
  · rename_i e
    have z := (p.decided a v).1.mp e
    obtain ⟨_,_,j,k⟩ := a.forest
    have o := (Service.success j (a.exact.change v) a.projects).mpr z
    have m : Conserved u (Panel.invocation (DTree.Admission.clean cfg) α true y ⟨i,Y,u⟩).val := by
      unfold Panel.invocation
      exact service .dense p.provision.all.scale p.provision.all.window
        p.direct a.available j k (Inventory.Account.free (show EmptyOn Y All from n))
        (want:=true) (fun _ => o)
    exact m.applied (Panel.full_val (DTree.Admission.clean cfg) α true y ⟨i,Y,u⟩)
  rfl

end
end FastLDMI.Audit.Mass
