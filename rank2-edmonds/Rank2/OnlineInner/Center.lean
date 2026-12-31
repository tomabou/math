import Rank2.OnlineInner.Solve
import Rank2.OnlineInner.Direct
import Rank2.OnlineInner.Plan
import Rank2.Internal.NoCenter

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Bridge
variable {m d k L c a b : ℕ} {A B : Wire}


@[noinline,nospecialize] def centerReduce (S : Supply) (need : Bool)
    (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d) (q : Guard (RawSolver d m))
    (e : Unit → EC q.spec c a) :
    EC (Cut.reduce need (S.kit d m L) hL o hd q.spec) (c+a+2097152) (a+16) := by
  have hs : permit ≤ c+a+2097152 := by unfold permit;omega
  exact (((normalize d m).mono hs le_rfl).seq
    (EC.scan (fun i => (Origin.incidentEC d i).mono hs le_rfl)
      (fun i => (Names.centerEC need S hL o hd i).mono hs le_rfl)
      (fun _ => (e ()).mono (by omega) le_rfl) (by omega))).up (by omega)

def centerLevel (S : Supply) (need : Bool)
    (o : Fin m) (hd : 6 ≤ d) (q : Guard (RawSolver d m))
    (e : Unit → EC q.spec c a) :
    EC (Cut.reduce need (S.kit d m (frames m)) (frames_pos m) o hd q.spec)
      (c+a+2097152+1) (a+16+1+1) :=
  openFrame (m:=m) (c:=c+a+2097152) (a:=a+16)
    (fun k h => (centerReduce S need (L:=k) (h.symm ▸ frames_pos m) o hd q e).adjust (by
      subst k
      rfl))
    (AtLeast.seq (normalize_floor d m) (AtLeast.none _))

noncomputable def built (S : Supply) (need : Bool) (f : Direct) : Family := fun d m =>
  if hm : 0 < m then
    if hd : 6 ≤ d then Cut.reduce need (S.kit d m (frames m)) (frames_pos m) ⟨0,hm⟩ hd (f d m)
    else noWitness m
  else noWitness m

def builtEC (S : Supply) (need : Bool) (f : Guard Direct) (e : DirectRun f.spec c a) :
    Runs (built S need f.spec) (c+a+2097152+1) (a+24) := by
  intro d m
  have ht : permit ≤ c+a+2097152+1 := by unfold permit;omega
  unfold built
  exact (EC.branchD (fun hm => EC.branchD
    (fun hd => (centerLevel S need ⟨0,hm⟩ hd (Guard.wrap (f.spec d m)) (fun _ =>
      (e d m).adjust (Guard.spec_wrap _).symm)).adjust (by rw [Guard.spec_wrap]))
    (fun _ => (emptyEC m).mono ht le_rfl))
    (fun _ => (emptyEC m).mono ht le_rfl)).up (by omega)

end Rank2.OnlineInner
