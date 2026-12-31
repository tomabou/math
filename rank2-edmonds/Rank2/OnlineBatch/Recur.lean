import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Front

/-! Coupled forward and backward online traversal. The additive
overhead of each level is covered by a visit to a nonempty bank. -/
set_option autoImplicit false
set_option maxRecDepth 3500
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c r l : ℕ} {I J O T B : Type}
    [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype O] [Address O] [Listing O]
    [Fintype T] [Address T] [Listing T]
    [Fintype B] [Address B] [Listing B] [DecidableEq B] [Numbered B]
    {b : Batches m B r} {u : Scheme n w H D} {v : LevelKernels d m a s T}

namespace LevelEC
@[macro_inline] def restRaw (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (Y : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l)
    {next : (B → Finset (Line m)) → α.Passage d s B T O l}
    (go : ∀ y : Labels B m, EF' (next (Slots.view id y)) notes c 5)
    (y : Labels B m × Site.Failure m O)
    (hc : k+3*limit m+fee O+203 ≤ c := by decide) :
    EF' (Site.rest u v α b p.logical F.view Y.view O (pages x) next (status id y))
      notes c (reverseFee m B O+67) := by
  rcases y with ⟨J,(_|⟨i,j⟩)⟩
  · rw [Site.rest]
    refine EF'.mono (a:=54+(1+1+reverseFee m B O+1+1+(5+1)+1+1)+1) ?_ le_rfl (by omega)
    refine EF'.bind (a:=54) (b:=1+1+reverseFee m B O+1+1+(5+1)+1+1) (through (go J)) ?_
    rintro ⟨z,o⟩
    exact ((e.resume f α h p F Y O o hc).right _).map
      (fun t => (Series.cons J z,t)) (fun _ => rfl)
  rw [Site.rest]
  refine EF'.mono (a:=1+1+reverseFee m B O+1+1+(5+1)+1+1) ?_ le_rfl (by omega)
  exact ((e.seed f α h p F Y i j hc).right _).map
    (fun t => (Series.cons J x,t)) (fun _ => rfl)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def restExec {K : Type} [Field K] [DecidableEq K]
    (α : Site m I J) (O : Type) [Fintype O] [Address O] [Listing O]
    (guarded : Guard (Courier d m s T B × ((B → Finset (Line m)) → α.Passage d s B T O l)))
    (e : LevelEC guarded.spec.1.package.device.level k) (f : SchemeEC guarded.spec.1.package.kernel.scheme)
    (h : BlocksEC guarded.spec.1.groups) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (Y : Reader B (Finset J))
    (x : Book B m l)
    (go : ∀ y : Labels B m, EF' (guarded.spec.2 (Slots.view id y)) notes c 5)
    (y : Labels B m × Site.Failure m O)
    (hc : k+3*limit m+fee O+203 ≤ c)
    (height : K → ℕ) (data : Storage (α.Gate d s B T O (l+1)) K) :=
  (restRaw e f α h p F Y O x go y hc).run height data

@[noinline, nospecialize] def restJob (α : Site m I J) (O : Type) [Fintype O] [Address O] [Listing O]
    (guarded : Guard (Courier d m s T B × ((B → Finset (Line m)) → α.Passage d s B T O l)))
    (e : LevelEC guarded.spec.1.package.device.level k) (f : SchemeEC guarded.spec.1.package.kernel.scheme)
    (h : BlocksEC guarded.spec.1.groups) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (Y : Reader B (Finset J))
    (x : Book B m l)
    (go : ∀ y : Labels B m, EF' (guarded.spec.2 (Slots.view id y)) notes c 5)
    (y : Labels B m × Site.Failure m O)
    (hc : k+3*limit m+fee O+203 ≤ c) :
    EF' (Site.rest guarded.spec.1.package.kernel.scheme guarded.spec.1.package.device.level α guarded.spec.1.groups p.logical F.view Y.view O (pages x) guarded.spec.2 (status id y))
      notes c (reverseFee m B O+67) :=
  { run := fun height data => restExec α O guarded e f h p F Y x go y hc height data
    ok := (restRaw e f α h p F Y O x go y hc).ok
    same := (restRaw e f α h p F Y O x go y hc).same }

@[macro_inline] def rest (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (Y : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l)
    {next : (B → Finset (Line m)) → α.Passage d s B T O l}
    (go : ∀ y : Labels B m, EF' (next (Slots.view id y)) notes c 5)
    (y : Labels B m × Site.Failure m O)
    (hc : k+3*limit m+fee O+203 ≤ c := by decide) :
    EF' (Site.rest u v α b p.logical F.view Y.view O (pages x) next (status id y))
      notes c (reverseFee m B O+67) :=
  Guard.call (P:=fun g : Courier d m s T B × ((B → Finset (Line m)) → α.Passage d s B T O l) =>
      LevelEC g.1.package.device.level k → SchemeEC g.1.package.kernel.scheme → BlocksEC g.1.groups → (∀ y : Labels B m, EF' (g.2 (Slots.view id y)) notes c 5) → EF' (Site.rest g.1.package.kernel.scheme g.1.package.device.level α g.1.groups p.logical F.view Y.view O (pages x) g.2 (status id y))
      notes c (reverseFee m B O+67))
    (fun g e f h go => restJob α O g e f h p F Y x go y hc)
    ((Courier.mk (Package.mk (Kernel.mk u) (Device.mk v)) b,next)) e f h go

@[macro_inline] def recurRaw (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l) (F : Reader B (Finset (Line m))) (hb : 0<Fintype.card B)
    (hc : k+6*limit m+6*limit (Fintype.card B)+4*fee O+2*fee T+4*fee B+2300 ≤ c := by decide) :
    EF' (Site.recur u v α b p.logical Y.view O (pages x) F.view) notes c 5 :=
  stepBook (X:=Slots B (Finset (Line m)))
    (P:=fun {_} z => ∀ F : Reader B (Finset (Line m)),
      EF' (Site.recur u v α b p.logical Y.view O (pages z) F.view) notes c 5)
    (fun _ _ => by
      rw [pages,Site.recur]
      let z : EC (Site.blank (W:=α.Gate d s B T O 0) m) c 2 := by emit_ec
      exact EF'.exec (view:=notes (B:=B) (m:=m) (l:=0)) (EC.fst.pair z) (Series.nil,.pass))
    (fun {j} J z go R => by
      rw [pages,Site.recur]
      let speed := k+3*limit m+3*limit (Numbered.size B)+2*fee O+2*fee T+3*fee B+1120
      have he : speed = k+3*limit m+3*limit (Fintype.card B)+2*fee O+2*fee T+3*fee B+1120 := by
        unfold speed;rw [Numbered.size_card]
      let a := e.front f α h p R Y O J j he.ge
      refine EF'.mount (k:=reverseFee m B O+67) a ?_ ?_ (by unfold reverseFee;omega)
        (by omega)
      · exact fun y => e.rest f α h p R Y O z (fun d => go () (Reader.fromSlots d)) y (by omega)
      exact Toll.finish (Toll.weaken (e.front_price f _ _ _ _ _ _ _ hb) (by omega))) x F

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def recurExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Courier d m s T B))
    (e : LevelEC guarded.spec.package.device.level k) (f : SchemeEC guarded.spec.package.kernel.scheme)
    (α : Site m I J) (h : BlocksEC guarded.spec.groups) (p : Districts (Fin m))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l) (F : Reader B (Finset (Line m))) (hb : 0<Fintype.card B)
    (hc : k+6*limit m+6*limit (Fintype.card B)+4*fee O+2*fee T+4*fee B+2300 ≤ c)
    (height : K → ℕ) (data : Storage (α.Gate d s B T O l) K) :=
  (recurRaw e f α h p Y O x F hb hc).run height data

@[noinline, nospecialize] def recurJob (guarded : Guard (Courier d m s T B))
    (e : LevelEC guarded.spec.package.device.level k) (f : SchemeEC guarded.spec.package.kernel.scheme)
    (α : Site m I J) (h : BlocksEC guarded.spec.groups) (p : Districts (Fin m))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l) (F : Reader B (Finset (Line m))) (hb : 0<Fintype.card B)
    (hc : k+6*limit m+6*limit (Fintype.card B)+4*fee O+2*fee T+4*fee B+2300 ≤ c) :
    EF' (Site.recur guarded.spec.package.kernel.scheme guarded.spec.package.device.level α guarded.spec.groups p.logical Y.view O (pages x) F.view) notes c 5 :=
  { run := fun height data => recurExec guarded e f α h p Y O x F hb hc height data
    ok := (recurRaw e f α h p Y O x F hb hc).ok
    same := (recurRaw e f α h p Y O x F hb hc).same }

@[macro_inline] def recur (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l) (F : Reader B (Finset (Line m))) (hb : 0<Fintype.card B)
    (hc : k+6*limit m+6*limit (Fintype.card B)+4*fee O+2*fee T+4*fee B+2300 ≤ c := by decide) :
    EF' (Site.recur u v α b p.logical Y.view O (pages x) F.view) notes c 5 :=
  Guard.call (P:=fun g : Courier d m s T B =>
      LevelEC g.package.device.level k → SchemeEC g.package.kernel.scheme → BlocksEC g.groups → EF' (Site.recur g.package.kernel.scheme g.package.device.level α g.groups p.logical Y.view O (pages x) F.view) notes c 5)
    (fun g e f h => recurJob g e f α h p Y O x F hb hc)
    (Courier.mk (Package.mk (Kernel.mk u) (Device.mk v)) b) e f h

end LevelEC
end Rank2.Online.Batch
