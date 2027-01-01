import FastLDMI.Audit.Mass.Filter
import FastLDMI.Tier.Readings.Price
import FastLDMI.Tier.Tiny.Order

/-! # Linking the filtered comparison to the concrete lower pricer -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Panel Tier.Tail Tier.Install
noncomputable section
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]
open Numeric Pulse Tier.Tiny

variable {cfg : Solver T I K} {loc : Site T I K} {γ n d R t : ℕ}

theorem packed {alg : Edit (Axes T I) K}
    (room : Fintype.card I + Fintype.card I ≤ Fintype.card T)
    (a : ∀ s, Serves alg s R t n cfg.threshold)
    (x : Strong loc) :
    Prices cfg (Tiny.price cfg alg) γ n R loc := by
  intro A α y f s o C F h p u v e d fee
  obtain ⟨P,M,b,z⟩ := h.forest
  have j := a s (posted room v b z p e d)
  have w : Rewrite.Witness P f.saved y.chart.live y.chart.price (weight α y.marks) := b.input
  have r := encode_val cfg.both cfg.right w o C
  obtain ⟨N,U,g⟩ := j.1
  have c := (fulfilled x v h b g p u).actual h v.toReview
  have l := charges c fee
  simp only [Tiny.price,display,bind_val,ref_val,r,Tiny.install,request]
  exact shift_mass g (show (newer P C).mate = FastLDMI.mate from w.mate) l

theorem prices {κ t : ℕ} {alg : Gliding.Weak.Algorithm (Axes T I) K}
    {patch : FastLDMI.Small.Patch (Axes T I) (Axes T I ⊕ Axes T I) K}
    (c : Tail.Ready cfg n d γ)
    (svc : Gliding.Weak.Service n κ alg)
    (localSvc : FastLDMI.Small.Service n cfg.threshold 4 t patch)
    (r : 100*(Balance.depth n+1) ≤ R)
    (room : Fintype.card I + Fintype.card I ≤ Fintype.card T)
    (x : Tiny.Strong loc) :
    Prices cfg (Readings.pricer cfg alg patch) γ n R loc := by
  obtain ⟨_,_,_,_,_,b⟩ := c.certified
  exact packed room
    (Readings.serves c.dimension b.provision.rates b.provision.kernels svc localSvc r) x


end
end FastLDMI.Audit.Mass
