import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Batches
import Rank2.OnlineBatch.IssuePrice

/-! Batch iteration. Only the current block is formed, and both
associated sets of labels are fetched from persistent tables. -/
set_option autoImplicit false
set_option maxRecDepth 4000
namespace Rank2.Online.Batch
open Large Listing
variable {d m n w H G a s k r c : ℕ}
    {I J B T : Type} [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    [Fintype T] [Address T] [Listing T] {u : LevelKernels d m a s T}
    {q : Scheme n w H G} {z : Batches m B r}

namespace LevelEC

theorem runList_price (e : LevelEC u k) (f : SchemeEC q)
    (α : Site m I J) (p : Districts (Fin m))
    (F : B → Finset (Line m)) (U : B → Finset J)
    (O : Type) [Fintype O] [Address O] [Listing O]
    (l : List B) (J₀ : B → Finset (Line m)) :
    Toll (Site.runList q u α z p.logical F U O l J₀) l.length := by
  induction l generalizing J₀ with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [Site.runList,List.length_cons,Nat.add_comm]
    exact Toll.bind (Toll.weaken (Toll.withData (e.issue_price f _ _ _ _ _ _ _)
      (AtLeast.none _) (fun _ => AtLeast.none _)) (by omega))
      (fun _ => Toll.map (ih _) _)

@[macro_inline] def blockIssue (e : LevelEC u k) (f : SchemeEC q)
    (α : Site m I J) (b : BlocksEC z) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (U : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (j : B) (J₀ : Labels B m)
    (hc : k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 ≤ c :=
      by decide) :
    EF' (Site.issue q u α p.logical (z.block j) (F.view j) (U.view j) O (Slots.view id J₀))
       (status id) (c+1) (2*limit (Fintype.card B)+498) := by
  have h : Toll (Site.issue q u α p.logical (z.block j) (F.view j) (U.view j) O
      (Slots.view id J₀)) (m+1) := e.issue_price f α p (z.block j) (F.view j) (U.view j) O (Slots.view id J₀)
  let w := limit (Fintype.card B)
  refine EF'.mono (a:=w+(w+494+1)+1+1+1) ?_ le_rfl (by unfold w;omega)
  refine EF'.prepareEq (fun _ => b.block j) (b.value j) (b.work j) (b.peak j) ?_
    (Toll.weaken h (by omega))
  intro D hD
  rw [← hD]
  exact F.access j (p:=fun E => Site.issue q u α p.logical D E (U.view j) O (Slots.view id J₀))
    (fun E => U.access j (p:=fun S => Site.issue q u α p.logical D E S O (Slots.view id J₀))
      (fun S => e.issue f α p D E S O J₀ hc))

variable [Numbered B]

@[macro_inline] def runList (e : LevelEC u k) (f : SchemeEC q)
    (α : Site m I J) (b : BlocksEC z) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (U : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (l : List B) (J₀ : Labels B m)
    (hc : k+3*limit m+3*limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+1120 ≤ c :=
      by decide) :
    EF' (Site.runList q u α z p.logical F.view U.view O l (Slots.view id J₀))
       (status id) c 1 :=
  descendList (P:=fun l => ∀ J₀ : Labels B m,
    EF' (Site.runList q u α z p.logical F.view U.view O l (Slots.view id J₀))
      (status id) c 1)
    (fun _ J₀ => by
      rw [Site.runList]
      exact EF'.ret (view:=status id) (J₀,(none : Site.Failure m O)))
    (fun i l next J₀ => by
      rw [Site.runList]
      let fuel := k+3*limit m+limit (Numbered.size B)+2*fee O+2*fee T+2*fee B+581
      have hf : fuel=k+3*limit m+limit (Fintype.card B)+2*fee O+2*fee T+2*fee B+581 :=
        by unfold fuel; rw [Numbered.size_card]
      let r := e.blockIssue (c:=fuel) f α b p F U O i J₀ hf.ge
      refine EF'.mount (k:=2) (r.fixed EC.arg (EC.snd.pair (EC.fst.seq EC.snd))) ?_ ?_
        (by omega) (by omega)
      · rintro ⟨J,t⟩
        exact (next () J).map (fun y => (y.1,Site.combine t y.2)) (fun _ => rfl)
      exact Toll.finish (Toll.weaken (Toll.withData (e.issue_price f _ _ _ _ _ _ _)
        (AtLeast.none _) (fun _ => AtLeast.none _)) (by omega))) l J₀

structure Courier (d m s : ℕ) (T B : Type) [Fintype T] where
  {length : ℕ}
  package : Package d m s T
  groups : Batches m B length

@[macro_inline] def runAllRaw (e : LevelEC u k) (f : SchemeEC q)
    (α : Site m I J) (b : BlocksEC z) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (U : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (J₀ : Labels B m)
    (hc : k+3*limit m+3*limit (Fintype.card B)+2*fee O+2*fee T+3*fee B+1120 ≤ c :=
      by decide) :
    EF' (Site.runAll q u α z p.logical F.view U.view O (Slots.view id J₀))
       (status id) c (fee B+2) := by
  rw [Site.runAll]
  refine EF'.mono (c:=c-fee B+fee B) (a:=1+fee B+1) ?_ (by omega) (by omega)
  refine EF'.enumerate (I:=B) ?_ ?_
  · intro l hl
    rw [← hl]
    exact e.runList f α b p F U O l J₀ (by omega)
  rw [← Finset.card_univ,← length_ordered]
  exact e.runList_price f _ _ _ _ _ _ _

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def runAllExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Courier d m s T B))
    (e : LevelEC guarded.spec.package.device.level k) (f : SchemeEC guarded.spec.package.kernel.scheme)
    (α : Site m I J) (b : BlocksEC guarded.spec.groups) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (U : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (J₀ : Labels B m)
    (hc : k+3*limit m+3*limit (Fintype.card B)+2*fee O+2*fee T+3*fee B+1120 ≤ c)
    (height : K → ℕ) (data : Storage (α.Lineup d s B T O) K) :=
  (runAllRaw e f α b p F U O J₀ hc).run height data

@[noinline, nospecialize] def runAllJob (guarded : Guard (Courier d m s T B))
    (e : LevelEC guarded.spec.package.device.level k) (f : SchemeEC guarded.spec.package.kernel.scheme)
    (α : Site m I J) (b : BlocksEC guarded.spec.groups) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (U : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (J₀ : Labels B m)
    (hc : k+3*limit m+3*limit (Fintype.card B)+2*fee O+2*fee T+3*fee B+1120 ≤ c) :
    EF' (Site.runAll guarded.spec.package.kernel.scheme guarded.spec.package.device.level α guarded.spec.groups p.logical F.view U.view O (Slots.view id J₀))
       (status id) c (fee B+2) :=
  { run := fun height data => runAllExec guarded e f α b p F U O J₀ hc height data
    ok := (runAllRaw e f α b p F U O J₀ hc).ok
    same := (runAllRaw e f α b p F U O J₀ hc).same }

@[macro_inline] def runAll (e : LevelEC u k) (f : SchemeEC q)
    (α : Site m I J) (b : BlocksEC z) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (U : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O]
    (J₀ : Labels B m)
    (hc : k+3*limit m+3*limit (Fintype.card B)+2*fee O+2*fee T+3*fee B+1120 ≤ c :=
      by decide) :
    EF' (Site.runAll q u α z p.logical F.view U.view O (Slots.view id J₀))
       (status id) c (fee B+2) :=
  Guard.call (P:=fun g : Courier d m s T B =>
      LevelEC g.package.device.level k → SchemeEC g.package.kernel.scheme → BlocksEC g.groups → EF' (Site.runAll g.package.kernel.scheme g.package.device.level α g.groups p.logical F.view U.view O (Slots.view id J₀))
       (status id) c (fee B+2))
    (fun g e f b => runAllJob g e f α b p F U O J₀ hc)
    (Courier.mk (Package.mk (Kernel.mk q) (Device.mk u)) z) e f b

end LevelEC
end Rank2.Online.Batch
