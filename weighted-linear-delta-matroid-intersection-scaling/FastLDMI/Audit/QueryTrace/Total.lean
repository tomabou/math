import FastLDMI.Audit.QueryTrace.Demand
import FastLDMI.Audit.DemandTrace.Domain

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Polar Bundle Arms Scaling Platter Finset Small
noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 350000
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L : Square T I K} {Y₀ : Badge.Info (Axes T I) K}
    {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w m : ℕ} {ε C : ℝ}
    {d : Platter.Plan ε (Axes T I) K} {h : Compressed.Catalog}
    {tt : Axis T} {ii : Axis I}

open Blocking.Tree

open DemandTrace

theorem total {p : ℕ} (rig : Global.Cache.Rig T I K p)
    (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (s : Platter.Scene d M γ f t c g w (plant F) X L Y₀ z) (alt : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (ok : Platter.Fits T I n m g w) (lim : ℕ) (use : permits d n g X.m) :
    let a := built rig d tt ii u n
    let A := physical (plant F) Y₀
    let y := solve a (X,A,z,F.live,g,lim)
    (∀ i ∈ calls y.path, LinkedCall a i) ∧
      Receipt a X A z F.live g y.value (DemandTrace.units a y.path) := by
  obtain ⟨b,e⟩ := solve_domain rig u tt ii s alt r strict ok lim use
  exact ⟨b,(receipt_iff ..).mpr e⟩

end
end FastLDMI.Audit.QueryTrace
