import FastLDMI.Audit.Calls.Receipt
import FastLDMI.Dune.Plant

/-! # Initialization of the extended heavy-child solver -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Calls
open Polar Arms Scaling
noncomputable section
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 280000


open Port Gale Coast Arms.TJ Arms.Portal Loom Dune
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {h q m : V → V} {B : Matrix V V K} {H δ : Finset V}
    {A : Site V K} {p : V} {l r : List V} {c : ℕ} {w : Many.Extended.Solver V K}

theorem dune_plant (v : Axis V) (k : ℕ) (e : Many.Extended.Serves w k c)
    (x : Dune.Input h q B A p H δ m l r k) :
    Linked (Begin v k w) (l,r,h,q,B,A,p,H,δ,m) 0 pass
      (Dune.plant v k w e.det (l,r,h,q,B,A,p,H,δ,m)) := by
  obtain ⟨N,t,n,d,a,_⟩ := Dune.run v k x
  have c₀ := Nat.le_of_add_left_le a.size
  obtain ⟨P,i,_⟩ := a
  obtain ⟨o,⟨u,f,_⟩,_⟩ := e.solve (i.many x.pins) (c₀.trans x.size)
  exact Linked.direct (p:=Begin v k w) (x:=(l,r,h,q,B,A,p,H,δ,m))
    (Dune.det (w:=w) v k e.det) ([],∅,Dune.empty V K) ⟨_,_,Begin.run d f⟩

end
end FastLDMI.Audit.Calls
