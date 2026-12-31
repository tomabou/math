import Rank2.OnlineBatch.MeasureGroup
import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Recollect
import Rank2.OnlineBatch.AllBatches

/-! Recover the one block responsible for a predecessor query.
The full upload already pays for the label scan and for measuring
the selected group. -/
set_option autoImplicit false
set_option maxRecDepth 3500
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c r : ℕ} {I J O T B : Type}
    [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype O] [Address O] [Listing O] [Fintype T] [Address T]
    [Fintype B] {b : Batches m B r}
    {u : Scheme n w H D} {v : LevelKernels d m a s T}

noncomputable def replay (q : Scheme n w H D) (v : LevelKernels d m a s T)
    (α : Site m I J) (p : Zones (Fin m)) (R : Finset (Fin m)) (i : R)
    (t : List (Fin m)) (F : Finset (Line m)) (Y : Finset J) (O : Type)
    [Fintype O] [Address O] :
    Flow (α.Replay d O) (Reporter.LineRow m) (Answer m) :=
  ((Site.arrange v α p F O).left _).bind fun E =>
    (Site.walkBack q v α p i.val t (sources Y E)).pre
      (Site.recollect q α p R i E Y)

namespace LevelEC

omit [Address T] in
theorem replay_price (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (p : Districts (Fin m)) (R : Finset (Fin m)) (i : R)
    (t : List (Fin m)) (F : Finset (Line m)) (Y : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O] :
    Toll (replay u v α p.logical R i t F Y O) m := by
  let z := e.arrange (c:=3*limit m+201) α p F O le_rfl
  rw [replay]
  refine @Toll.weaken _ _ _ (0+m) m _ ?_ (Nat.le_add_left ..)
  refine @Toll.bind _ _ _ _ _ 0 m _ _ (Toll.left z.passes _) ?_
  intro E
  let g := e.walkBack f α p i.val t (sources Y E) _ rfl _ rfl le_rfl
  let _ : Packable (α.TestIn d (p.logical.group i.val).card (Y ⊕ E)) := by
    unfold Site.TestIn Site.Old Reporter.Input
    exact @Packable.instBoth _ _ (@Packable.instBoth _ _ inferInstance inferInstance)
      (@Packable.instBoth _ _ inferInstance inferInstance)
  refine @Toll.pre _ _ _ _ m 0 _ _ (EF'.passes g) ?_
  rw [Site.recollect]
  refine AtLeast.weaken (Toll.route (upload_price _ _) (fun _ => AtLeast.none _)) ?_
  omega

@[macro_inline] def replayAt (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (p : Districts (Fin m)) (R : Finset (Fin m)) (i : R)
    (t : List (Fin m)) (F : Finset (Line m)) (Y : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (G : Finset (Fin m)) (hG : G = p.logical.group i.val)
    (z : ℕ) (hz : z=G.card) (hc : k+3*limit m+fee O+201 ≤ c := by decide) :
    EF (replay u v α p.logical R i t F Y O) c (limit m+fee O+956) := by
  rw [replay]
  refine EF'.mono (a:=88+(fee O+498+1+(limit m+2*3+360)+1)+1) ?_ le_rfl (by omega)
  refine EF'.bind (a:=88) (b:=fee O+498+1+(limit m+2*3+360)+1)
    ((e.arrange α p F O (by omega)).left _) ?_
  intro E
  let h := e.walkBack (c:=c) f α p i.val t (sources Y E) G hG z hz
    (by change k+limit m+3*3+48 ≤ c;omega)
  exact h.pre (f.recollect α p R i E Y G hG (by omega))

@[macro_inline] def replayOneRaw (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (p : Districts (Fin m)) (R : Finset (Fin m)) (i : R)
    (t : List (Fin m)) (F : Finset (Line m)) (Y : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+202 ≤ c := by decide) :
    EF (replay u v α p.logical R i t F Y O) c (2*limit m+fee O+959) := by
  let r := p.group
  refine EF'.mono (c:=c-1+1)
    (a:=limit (Fintype.card (Fin m))+(limit m+fee O+956+1+1)+1) ?_
    (by omega) (by rw [Fintype.card_fin];omega)
  refine EF'.fetch (i:=p.logical.group i.val) (fun _ => r.read i.val) rfl (r.work _) (r.peak _) ?_
  intro G hG
  refine EF'.prepareEq (i:=G.card) (d:=1) (n:=m) (fun _ => sized G (some m))
    (by rw [sized_eq];rfl)
    (sized_work G (some m) (by simpa using G.card_le_univ) le_rfl) (by rw [sized_eq];rfl)
    (fun z hz => e.replayAt f α p R i t F Y O G hG z hz (by omega)) ?_
  exact e.replay_price f _ _ _ _ _ _ _ _

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def replayOneExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Package d m s T))
    (e : LevelEC guarded.spec.device.level k) (f : SchemeEC guarded.spec.kernel.scheme)
    (α : Site m I J) (p : Districts (Fin m)) (R : Finset (Fin m)) (i : R)
    (t : List (Fin m)) (F : Finset (Line m)) (Y : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+202 ≤ c)
    (height : K → ℕ) (data : Storage (α.Replay d O) K) :=
  (replayOneRaw e f α p R i t F Y O hc).run height data

@[noinline, nospecialize] def replayOneJob (guarded : Guard (Package d m s T))
    (e : LevelEC guarded.spec.device.level k) (f : SchemeEC guarded.spec.kernel.scheme)
    (α : Site m I J) (p : Districts (Fin m)) (R : Finset (Fin m)) (i : R)
    (t : List (Fin m)) (F : Finset (Line m)) (Y : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+202 ≤ c) :
    EF (replay guarded.spec.kernel.scheme guarded.spec.device.level α p.logical R i t F Y O) c (2*limit m+fee O+959) :=
  { run := fun height data => replayOneExec guarded e f α p R i t F Y O hc height data
    ok := (replayOneRaw e f α p R i t F Y O hc).ok
    same := (replayOneRaw e f α p R i t F Y O hc).same }

@[macro_inline] def replayOne (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (p : Districts (Fin m)) (R : Finset (Fin m)) (i : R)
    (t : List (Fin m)) (F : Finset (Line m)) (Y : Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+202 ≤ c := by decide) :
    EF (replay u v α p.logical R i t F Y O) c (2*limit m+fee O+959) :=
  Guard.call (P:=fun g : Package d m s T =>
      LevelEC g.device.level k → SchemeEC g.kernel.scheme → EF (replay g.kernel.scheme g.device.level α p.logical R i t F Y O) c (2*limit m+fee O+959))
    (fun g e f => replayOneJob g e f α p R i t F Y O hc)
    (Package.mk (Kernel.mk u) (Device.mk v)) e f

@[macro_inline] def replayBlock (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m)) (j : B)
    (i : b.block j) (t : List (Fin m)) (F : Reader B (Finset (Line m)))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+203 ≤ c := by decide) :
    EF (replay u v α p.logical (b.block j) i t (F.view j) (Y.view j) O)
      c (2*limit m+2*limit (Fintype.card B)+fee O+963) := by
  let w := limit (Fintype.card B)
  refine EF'.mono (c:=c-1+1) (a:=w+(w+(2*limit m+fee O+959)+1)+1+1+1)
    ?_ (by omega) (by unfold w;omega)
  refine EF'.prepareEq (fun _ => h.block j) (h.value j) (h.work j) (h.peak j) ?_
    (e.replay_price f _ _ _ _ _ _ _ _)
  intro R hR
  let z : R := ⟨i.val,by simp [hR]⟩
  have hz : replay u v α p.logical (b.block j) i t (F.view j) (Y.view j) O =
      replay u v α p.logical R z t (F.view j) (Y.view j) O := by subst R;rfl
  rw [hz]
  exact F.access j (p:=fun E => replay u v α p.logical R z t E (Y.view j) O)
    (fun E => Y.access j (p:=fun S => replay u v α p.logical R z t E S O)
      (fun S => e.replayOne f α p R z t E S O (by omega)))

@[macro_inline] def retryRaw (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (i : Fin m) (t : List (Fin m)) (F : Reader B (Finset (Line m)))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+203 ≤ c := by decide) :
    EF (Site.retry u v α b p.logical i t F.view Y.view O)
      c (2*limit m+2*limit (Fintype.card B)+fee O+963) := by
  let x : b.block (h.owner i) := ⟨i,by rw [h.exact];exact b.contains i⟩
  have hz : ∀ j, j=b.owner i → ∀ hi : i ∈ b.block j,
      Site.retry u v α b p.logical i t F.view Y.view O =
      replay u v α p.logical (b.block j) ⟨i,hi⟩ t (F.view j) (Y.view j) O := by
    rintro j rfl hi
    rfl
  rw [hz (h.owner i) (by rw [h.exact]) x.property]
  exact e.replayBlock f α h p _ x t F Y O hc

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def retryExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Courier d m s T B))
    (e : LevelEC guarded.spec.package.device.level k) (f : SchemeEC guarded.spec.package.kernel.scheme)
    (α : Site m I J) (h : BlocksEC guarded.spec.groups) (p : Districts (Fin m))
    (i : Fin m) (t : List (Fin m)) (F : Reader B (Finset (Line m)))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+203 ≤ c)
    (height : K → ℕ) (data : Storage (α.Replay d O) K) :=
  (retryRaw e f α h p i t F Y O hc).run height data

@[noinline, nospecialize] def retryJob (guarded : Guard (Courier d m s T B))
    (e : LevelEC guarded.spec.package.device.level k) (f : SchemeEC guarded.spec.package.kernel.scheme)
    (α : Site m I J) (h : BlocksEC guarded.spec.groups) (p : Districts (Fin m))
    (i : Fin m) (t : List (Fin m)) (F : Reader B (Finset (Line m)))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+203 ≤ c) :
    EF (Site.retry guarded.spec.package.kernel.scheme guarded.spec.package.device.level α guarded.spec.groups p.logical i t F.view Y.view O)
      c (2*limit m+2*limit (Fintype.card B)+fee O+963) :=
  { run := fun height data => retryExec guarded e f α h p i t F Y O hc height data
    ok := (retryRaw e f α h p i t F Y O hc).ok
    same := (retryRaw e f α h p i t F Y O hc).same }

@[macro_inline] def retry (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (i : Fin m) (t : List (Fin m)) (F : Reader B (Finset (Line m)))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (hc : k+3*limit m+fee O+203 ≤ c := by decide) :
    EF (Site.retry u v α b p.logical i t F.view Y.view O)
      c (2*limit m+2*limit (Fintype.card B)+fee O+963) :=
  Guard.call (P:=fun g : Courier d m s T B =>
      LevelEC g.package.device.level k → SchemeEC g.package.kernel.scheme → BlocksEC g.groups → EF (Site.retry g.package.kernel.scheme g.package.device.level α g.groups p.logical i t F.view Y.view O)
      c (2*limit m+2*limit (Fintype.card B)+fee O+963))
    (fun g e f h => retryJob g e f α h p i t F Y O hc)
    (Courier.mk (Package.mk (Kernel.mk u) (Device.mk v)) b) e f h

end LevelEC
end Rank2.Online.Batch
