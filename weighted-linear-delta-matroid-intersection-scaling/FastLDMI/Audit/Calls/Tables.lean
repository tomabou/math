import FastLDMI.Audit.Calls.Receipt
import FastLDMI.TS2.Flat.Api
import FastLDMI.TS2.Flat.Ask
import FastLDMI.TS2.Flat.Survey
import FastLDMI.TS2.Strip.Call

/-! # Fixed-size table engines, coordinates and strip mesh -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Calls
open Polar Arms Scaling
noncomputable section
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 280000


open TS2
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {h : V → V} {B : Matrix V V K} {n k l : ℕ}
open TF Dag

section
open TS2.Flat
variable {X : Site V K} {F : Book V K n} {J : Api V K}

theorem flat_init (d : Axis V) (c : Clean h B X.zone) (x : X.Active h B)
    (b : Fintype.card V ≤ 2^k) :
    Linked (prepare d h B k) X 0 pass (Flat.init d h B k X) := by
  obtain ⟨⟨E,m,r⟩,z⟩ := Fetch.builds d c x b
  obtain ⟨_,_,_,g⟩ := z E m r
  exact Linked.direct (p:=prepare d h B k) (x:=X)
    (prepare_single d h B k) (unused X) ⟨⟨E,g⟩,m,r⟩

omit [DecidableEq K] in
theorem flat_fetch (g : TF.Good J.val F l) (i : Fin n) :
    Linked J.val.fetch i.val 0 pass (Flat.fetch J i.val) :=
  Linked.direct (p:=J.val.fetch) (x:=i.val) J.property [] (g.exists_fetch i)

theorem flat_eval (E : Engine V K) (r : V → K) :
    Linked (evaluator E) r 0 pass (Flat.eval E r) :=
  Linked.direct (p:=evaluator E) (x:=r) (determined E) []
    ⟨(E.eval r).result,(E.eval r).time,rfl,rfl⟩

theorem flat_pour (d : Axis V) (f : V → K) (c : Clean h B univ) :
    Linked (survey d h B) f 0 pass (Flat.pour d h B f) := by
  obtain ⟨P,u,m,r⟩ := Coordinates.poured d f c
  exact Linked.direct (p:=survey d h B) (x:=f)
    (survey_single d h B) [] ⟨P,m,u,r⟩

end

section
open TS2.Strip Coordinates
variable [Fintype I] [DecidableEq I] {U : I → Finset V} {p : Rig I V}

theorem strip_solve (g : p.Good) (w : ∀ q, Whole h (U q)) (c : Clean h B univ) :
    Linked (Strip.procedure p h B U) univ 0 pass (Strip.solve p h B U) := by
  obtain ⟨A,m,r,_⟩ := exists_mesh g w c
  exact Linked.direct (p:=Strip.procedure p h B U) (x:=univ)
    (Strip.single p h B U) (fun _ => []) ⟨A,m,r⟩

end

end
end FastLDMI.Audit.Calls
