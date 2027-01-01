import FastLDMI.Audit.Calls.Receipt
import FastLDMI.Brook.Main

/-! # Fetching a table and installing the resulting subroutine -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Calls
open Polar Arms Scaling
noncomputable section
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 280000


open Gale Coast Arms.TJ Shoal Crag Reef Brook
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {h q m : V → V} {B : Matrix V V K} {H δ : Finset V} {A : Site V K}
    {n c k : ℕ} {F : TF.Book V K n} {o : TJ.Extended.Reply V K}

theorem brook_support (w : Built h q B A H δ m F o c) (d : Axis V) (i : Fin n) :
    Linked (Brook.graph o) i.val 4 (follow (Cove.lists d)) (Brook.support d o i ()) := by
  obtain ⟨s,t,p⟩ := w.good.exists_fetch i
  refine Linked.through (p:=Brook.graph o) (x:=i.val) (Brook.det _) []
    ⟨s,t,w.unique,p⟩ (Cove.lists d) rfl ?_
  simp only [Brook.support,Pulse.bind_time,Pulse.ref_time]
  omega

/-- The continuation in `Brook.compute`, including accesses to the
fields of the returned engine. -/
def finish (U : Type) (d : Axis V) (δ : Finset V) (m : V → V) (A : Site V K)
    (o : TJ.Extended.Reply V K) := do
  let x ← Pulse.ref o.api
  let n ← Pulse.ref x.width
  Brook.install U d δ m A o n

theorem brook_compute (U : Type) (d : Axis V) {w : TJ.Extended.Solver V K}
    (e : TJ.Extended.Serves w k c) (x : Brook.Input h q B A H δ m)
    (j : A.zone.card ≤ 2^k) :
    Linked w (q,B,A,δ,m) 22 (follow (finish U d δ m A))
      (Brook.compute U d w e.det q B A δ m) := by
  obtain ⟨o,⟨t,r,_⟩,_⟩ := e.solve x.toInput j
  refine Linked.through (p:=w) (x:=(q,B,A,δ,m)) e.det (Brook.empty A.pivot K)
    ⟨o,t,r⟩ (finish U d δ m A) rfl ?_
  simp only [Brook.compute,finish,Pulse.bind_time,Pulse.ref_time,Pulse.join,
    Pulse.ref_val]
  omega

end
end FastLDMI.Audit.Calls
