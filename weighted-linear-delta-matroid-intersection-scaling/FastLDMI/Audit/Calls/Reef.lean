import FastLDMI.Audit.Calls.Receipt
import FastLDMI.Reef.Engine

/-! # Building and replaying a recorded elimination -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Calls
open Arms Scaling
noncomputable section
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 280000


open Reef Dag TJ TJ.Cull Wave

variable {I K E : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {A U : Finset I} {C : Board I K} {ρ : I → K} {k p : I}
    {T : List (I × I)} {s : Wave.State I}
    {l : List E} {d : E → Column I K} {f : E → Bool}
    {w : List (E × Note I K)} {a₀ : Cell E I K} {X : E → K} {D : Footer I K}

theorem reef_compile (o : Order I) (b : Dock C A p k) (h : U ⊆ univ.erase k)
    (j : ∀ e ∈ l, New A k (d e) (lit (d e))) (f : E → Bool)
    (v : T.length ≤ Fintype.card I) :
    Linked (engine o) (C,A,p,k,U,d,f,l,T) 0 pass (Reef.compile o (C,A,p,k,U,d,f,l,T)) := by
  obtain ⟨e,_⟩ := begin_spec o k U
  obtain ⟨w,z,a,n,x,_,p₁,_⟩ := execute o b (Wave.Valid.first b h) j f
  obtain ⟨D,m,y,_⟩ := finish o p₁.valid.2 v
  have m₁ : engine o (C,A,p,k,U,d,f,l,T) (w,D) ((beginAt o k U).time+a+m+overhead) :=
    ⟨_,_,_,by rw [e];exact x,y,rfl⟩
  exact Linked.direct (p:=engine o) (x:=(C,A,p,k,U,d,f,l,T))
    (engine_det o) ([],⟨[],[]⟩) ⟨_,_,m₁⟩

theorem reef_recover (h : Reef.Group C A p k s d f w T D)
    (v : First (score k ρ X) a₀ (all false C w D)) (o : Order I) :
    Linked (Reef.find o) a₀ 0 pass (Reef.recover o a₀) := by
  obtain ⟨q,n,r⟩ := recover_terminates (h.replay v.mem).1 o a₀.label
  exact Linked.direct (p:=Reef.find o) (x:=a₀) (Reef.det o) ∅ ⟨q,n,r⟩

end
end FastLDMI.Audit.Calls
