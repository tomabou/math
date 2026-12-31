import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Make

/-! Align and submit one batch. The mask difference is collected in
one traversal directly into a duplicate-free list. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace Rank2.Online.Batch
open Large Listing
variable {d m n w H G a s k c : ℕ}
    {I J B T : Type} [Fintype I] [Address I] [Fintype J] [Address J] [DecidableEq J]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    [Fintype T] [Address T] [Listing T] {u : LevelKernels d m a s T}
    {q : Scheme n w H G}

@[macro_inline] def exclude {A : Wire} {X : Type} [Fintype X] [Address X] [Listing X]
    [DecidableEq X] (S T : Finset X) (hc : fee X+4 ≤ c := by decide) :
    EF ((PutMask.difference (W:=A) S T).map List.toFinset) c (3*fee X+16) :=
  ((EF.collectSet (p:=PutMask.omitted) (fun i => EC.omitted i (by omega)) (by omega)).runOn
    (EC.setup S T (by omega))).mono le_rfl (by omega)

@[macro_inline] def SchemeEC.alignSet (f : SchemeEC q) (p : Districts (Fin m))
    (F : Finset (Line m)) (hc : 3*limit m+201 ≤ c := by decide) :
    EF (Site.align q p.logical F) c 44 :=
  EF'.bind (f:=fun D => (PutMask.difference F D).map List.toFinset)
    (f.align p F hc) (fun D => exclude F D (by change 3+4 ≤ c;omega))

namespace LevelEC
@[macro_inline] def arrangeRaw (e : LevelEC u k) (α : Site m I J)
    (p : Districts (Fin m)) (F : Finset (Line m)) (O : Type)
    (hc : 3*limit m+201 ≤ c := by decide) :
    EF (Site.arrange u α p.logical F O) c 77 :=
  (((e.compact.alignSet p F hc).right α.Frame).right (Point d)).right _

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def arrangeExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Device d m s T))
    (e : LevelEC guarded.spec.level k) (α : Site m I J)
    (p : Districts (Fin m)) (F : Finset (Line m)) (O : Type)
    (hc : 3*limit m+201 ≤ c)
    (height : K → ℕ) (data : Storage (α.Job d O) K) :=
  (arrangeRaw e α p F O hc).run height data

@[noinline, nospecialize] def arrangeJob (guarded : Guard (Device d m s T))
    (e : LevelEC guarded.spec.level k) (α : Site m I J)
    (p : Districts (Fin m)) (F : Finset (Line m)) (O : Type)
    (hc : 3*limit m+201 ≤ c) :
    EF (Site.arrange guarded.spec.level α p.logical F O) c 77 :=
  { run := fun height data => arrangeExec guarded e α p F O hc height data
    ok := (arrangeRaw e α p F O hc).ok
    same := (arrangeRaw e α p F O hc).same }

@[macro_inline] def arrange (e : LevelEC u k) (α : Site m I J)
    (p : Districts (Fin m)) (F : Finset (Line m)) (O : Type)
    (hc : 3*limit m+201 ≤ c := by decide) :
    EF (Site.arrange u α p.logical F O) c 77 :=
  Guard.call (P:=fun g : Device d m s T =>
      LevelEC g.level k → EF (Site.arrange g.level α p.logical F O) c 77)
    (fun g e => arrangeJob g e α p F O hc)
    (Device.mk u) e

@[macro_inline] def submit (e : LevelEC u k) (f : SchemeEC q) (α : Site m I J)
    (p : Districts (Fin m)) (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O] (J₀ : Labels B m) (A : Finset (Line m))
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 ≤ c :=
      by decide) :
    EF' (Site.submit q u α p.logical D E U O (Slots.view id J₀) A) (status id) c 347 := by
  let r := e.requestSet p D E U O A J₀ hc
  rw [Site.submit]
  refine EF'.after (a:=344) (b:=1) ?_ (fun _ => EC.fst)
  exact r.pre
    (EC.fst.pair ((EC.snd.seq (f.build α p A E U (by omega))).pair
      (EC.buildSet p.active (by change 1+3 ≤ c;omega))))

structure Package (d m s : ℕ) (T : Type) [Fintype T] where
  kernel : Kernel
  device : Device d m s T

@[macro_inline] def issueRaw (e : LevelEC u k) (f : SchemeEC q) (α : Site m I J)
    (p : Districts (Fin m)) (D : Finset (Fin m)) (F : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O] (J₀ : Labels B m)
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 ≤ c :=
      by decide) :
    EF' (Site.issue q u α p.logical D F U O (Slots.view id J₀)) (status id) c 494 := by
  rw [Site.issue]
  refine EF'.bind (a:=88) (b:=405) ((e.arrange α p F O (by omega)).right _) ?_
  intro E
  exact EF'.bind (upload (c:=c) p D (by omega))
    (fun A => e.submit f α p D E U O J₀ A hc)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def issueExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Package d m s T))
    (e : LevelEC guarded.spec.device.level k) (f : SchemeEC guarded.spec.kernel.scheme) (α : Site m I J)
    (p : Districts (Fin m)) (D : Finset (Fin m)) (F : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O] (J₀ : Labels B m)
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 ≤ c)
    (height : K → ℕ) (data : Storage (α.Lineup d s B T O) K) :=
  (issueRaw e f α p D F U O J₀ hc).run height data

@[noinline, nospecialize] def issueJob (guarded : Guard (Package d m s T))
    (e : LevelEC guarded.spec.device.level k) (f : SchemeEC guarded.spec.kernel.scheme) (α : Site m I J)
    (p : Districts (Fin m)) (D : Finset (Fin m)) (F : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O] (J₀ : Labels B m)
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 ≤ c) :
    EF' (Site.issue guarded.spec.kernel.scheme guarded.spec.device.level α p.logical D F U O (Slots.view id J₀)) (status id) c 494 :=
  { run := fun height data => issueExec guarded e f α p D F U O J₀ hc height data
    ok := (issueRaw e f α p D F U O J₀ hc).ok
    same := (issueRaw e f α p D F U O J₀ hc).same }

@[macro_inline] def issue (e : LevelEC u k) (f : SchemeEC q) (α : Site m I J)
    (p : Districts (Fin m)) (D : Finset (Fin m)) (F : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O] (J₀ : Labels B m)
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 ≤ c :=
      by decide) :
    EF' (Site.issue q u α p.logical D F U O (Slots.view id J₀)) (status id) c 494 :=
  Guard.call (P:=fun g : Package d m s T =>
      LevelEC g.device.level k → SchemeEC g.kernel.scheme → EF' (Site.issue g.kernel.scheme g.device.level α p.logical D F U O (Slots.view id J₀)) (status id) c 494)
    (fun g e f => issueJob g e f α p D F U O J₀ hc)
    (Package.mk (Kernel.mk q) (Device.mk u)) e f

end LevelEC
end Rank2.Online.Batch
