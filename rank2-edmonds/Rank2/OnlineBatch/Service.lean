import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Repivot

/-! Serve all groups, including repeated visits. Every reference
visit invokes elimination and consequently pays even at size zero. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m N w H D c a : ℕ} {u : Scheme N w H D} {X Y : Type}
    [Fintype X] {A B : Wire}

@[macro_inline] def fromReader (d : Reader X Y) (i : X) {p : Y → Code A B}
    (e : ∀ j, EC (p j) c a) :
    EC (p (d.view i)) c (limit (Fintype.card X)+a+1) :=
  EC.fetch (fun _ => d.read i) rfl (d.work i) (d.peak i)
    (fun j h => by rw [Reader.view,← h];exact e j)

namespace SchemeEC
theorem service_step (f : SchemeEC u) (G : Finset (Fin m)) :
    AtLeast ((u.repivot G).pair .snd) 1 :=
  AtLeast.pair (f.repivot_price G) (AtLeast.none _)

theorem service_price (f : SchemeEC u) (p : Zones (Fin m)) (l : List (Fin m)) :
    AtLeast (u.service p l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    rw [Scheme.service,List.length_cons,Nat.add_comm]
    exact AtLeast.seq (f.service_step _) ih

@[macro_inline] def service (f : SchemeEC u) (p : Districts (Fin m)) (l : List (Fin m))
    (hc : 3*limit m+200 ≤ c := by decide) :
    EC (u.service p.logical l) c 1 :=
  descendList (P:=fun l => EC (u.service p.logical l) c 1)
    (fun _ => EC.fst)
    (fun i _ next => by
      rw [Scheme.service]
      let e := fromReader p.group i (p:=u.repivot)
        (fun G => f.repivot (c:=2*limit m+28) G le_rfl)
      exact EC.visit (e.pair EC.snd) next (f.service_step _) (by rw [Fintype.card_fin];omega)) l

@[macro_inline] def serviceAllRaw (f : SchemeEC u) (p : Districts (Fin m))
    (hc : 3*limit m+201 ≤ c := by decide) :
    EC (u.service p.logical (ordered Finset.univ)) c 3 := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.enumerate (I:=Fin m) ?_ ?_
  · intro l hl
    rw [← hl]
    exact f.service p l (by omega)
  rw [← Finset.card_univ,← length_ordered]
  exact f.service_price _ _

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def serviceAllExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (p : Districts (Fin m))
    (hc : 3*limit m+201 ≤ c)
    (height : K → ℕ) (data : Storage (Scheme.Serve m) K) :=
  (serviceAllRaw f p hc).run height data

@[noinline, nospecialize] def serviceAllJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (p : Districts (Fin m))
    (hc : 3*limit m+201 ≤ c) :
    EC (guarded.spec.scheme.service p.logical (ordered Finset.univ)) c 3 :=
  { run := fun height data => serviceAllExec guarded f p hc height data
    ok := (serviceAllRaw f p hc).ok
    same := (serviceAllRaw f p hc).same }

@[macro_inline] def serviceAll (f : SchemeEC u) (p : Districts (Fin m))
    (hc : 3*limit m+201 ≤ c := by decide) :
    EC (u.service p.logical (ordered Finset.univ)) c 3 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (g.scheme.service p.logical (ordered Finset.univ)) c 3)
    (fun g f => serviceAllJob g f p hc)
    (Kernel.mk u) f

@[macro_inline] def diagSet (hc : 10 ≤ c := by decide) :
    EF (Scheme.diagSet (m:=m)) c 6 := by
  refine EF.collectSet (a:=0) (fun i => ?_) (by change 0+3+4 ≤ c;omega)
  emit_ec

@[macro_inline] def align (f : SchemeEC u) (p : Districts (Fin m))
    (S : Finset (Line m)) (hc : 3*limit m+201 ≤ c := by decide) :
    EF (u.align p.logical S) c 18 := by
  exact EF'.bind (f:=fun _ => Scheme.diagSet)
    (EF.exec ((EC.buildSet S (by change 3+3 ≤ c;omega)).keep (f.serviceAll p hc)) ())
    (fun _ => diagSet (by omega))

end SchemeEC
end Rank2.Online.Batch
