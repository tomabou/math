import Rank2.OnlineBatch.Issue
import Rank2.OnlineBatch.Carry
import Rank2.Large.Seed

/-! The reverse pass traverses a single list of failed groups.
A predecessor label is decoded directly from the sum tag. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c : ℕ} {I J U T : Type} [Fintype T] [Address T]
    [Fintype I] [Address I] [Fintype J] [Address J]
    [Fintype U] [Address U] [Listing U] [DecidableEq U]
    {u : Scheme n w H D} {v : LevelKernels d m a s T}

@[macro_inline] def SchemeEC.reply (f : SchemeEC u) (α : Site m I J)
    (p : Districts (Fin m)) (i : Fin m) (l : List (Fin m)) (r : U → Option (Fin m))
    (G : Finset (Fin m)) (hG : G = p.logical.group i) (y : Option U)
    (hc : limit m+24 ≤ c := by decide) :
    EF (Site.reply u α p.logical i l r y) c (limit m+206) := by
  cases y with
  | none =>
    rw [Site.reply]
    exact (EF.exec (EC.fst.seq EC.snd) _).mono le_rfl (by omega)
  | some j =>
    rw [Site.reply]
    cases h : r j with
    | none => exact (EF.exec (EC.fst.seq EC.snd) _).mono le_rfl (by omega)
    | some t =>
      simp only
      let e := p.group
      refine EF'.mono (a:=limit (Fintype.card (Fin m))+205+1) ?_ le_rfl
        (by rw [Fintype.card_fin])
      refine EF'.fetch (i:=p.logical.group t) (fun _ => e.read t) rfl (e.work t) (e.peak t) ?_
      intro A hA
      rw [← hG,← hA]
      exact EF.exec (((EC.fst.seq EC.fst).pair EC.snd).seq (f.carry α G A hc)) _

@[macro_inline] def LevelEC.walkBackRaw (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (p : Districts (Fin m)) (i : Fin m) (l : List (Fin m))
    (r : U → Option (Fin m)) (G : Finset (Fin m)) (hG : G = p.logical.group i)
    (z : ℕ) (hz : z=G.card) (hc : k+limit m+3*fee U+48 ≤ c := by decide) :
    EF (Site.walkBack u v α p.logical i l r) c (limit m+2*fee U+360) := by
  rw [Site.walkBack]
  refine EF'.mono (a:=1+1+(2*fee U+142)+1+1+(5+1)+1+(limit m+206)+1)
    ?_ le_rfl (by omega)
  refine EF'.bind (view:=id) (a:=1+1+(2*fee U+142)+1+1+(5+1)+1)
    (b:=limit m+206) ?_ (fun y => f.reply α p i l r G hG y (by omega))
  rw [← hG,← hz]
  exact (e.test.report e.compact (by omega)).right _

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def LevelEC.walkBackExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (LevelEC.Package d m s T))
    (e : LevelEC guarded.spec.device.level k) (f : SchemeEC guarded.spec.kernel.scheme)
    (α : Site m I J) (p : Districts (Fin m)) (i : Fin m) (l : List (Fin m))
    (r : U → Option (Fin m)) (G : Finset (Fin m)) (hG : G = p.logical.group i)
    (z : ℕ) (hz : z=G.card) (hc : k+limit m+3*fee U+48 ≤ c)
    (height : K → ℕ) (data : Storage (α.TestIn d (p.logical.group i).card U) K) :=
  (LevelEC.walkBackRaw e f α p i l r G hG z hz hc).run height data

@[noinline, nospecialize] def LevelEC.walkBackJob (guarded : Guard (LevelEC.Package d m s T))
    (e : LevelEC guarded.spec.device.level k) (f : SchemeEC guarded.spec.kernel.scheme)
    (α : Site m I J) (p : Districts (Fin m)) (i : Fin m) (l : List (Fin m))
    (r : U → Option (Fin m)) (G : Finset (Fin m)) (hG : G = p.logical.group i)
    (z : ℕ) (hz : z=G.card) (hc : k+limit m+3*fee U+48 ≤ c) :
    EF (Site.walkBack guarded.spec.kernel.scheme guarded.spec.device.level α p.logical i l r) c (limit m+2*fee U+360) :=
  { run := fun height data => LevelEC.walkBackExec guarded e f α p i l r G hG z hz hc height data
    ok := (LevelEC.walkBackRaw e f α p i l r G hG z hz hc).ok
    same := (LevelEC.walkBackRaw e f α p i l r G hG z hz hc).same }

@[macro_inline] def LevelEC.walkBack (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (p : Districts (Fin m)) (i : Fin m) (l : List (Fin m))
    (r : U → Option (Fin m)) (G : Finset (Fin m)) (hG : G = p.logical.group i)
    (z : ℕ) (hz : z=G.card) (hc : k+limit m+3*fee U+48 ≤ c := by decide) :
    EF (Site.walkBack u v α p.logical i l r) c (limit m+2*fee U+360) :=
  Guard.call (P:=fun g : LevelEC.Package d m s T =>
      LevelEC g.device.level k → SchemeEC g.kernel.scheme → EF (Site.walkBack g.kernel.scheme g.device.level α p.logical i l r) c (limit m+2*fee U+360))
    (fun g e f => LevelEC.walkBackJob g e f α p i l r G hG z hz hc)
    (LevelEC.Package.mk (Kernel.mk u) (Device.mk v)) e f

end Rank2.Online.Batch
