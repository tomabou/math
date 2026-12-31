import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.History
import Rank2.OnlineBatch.InitialFiles

/-! Empty request stores and the first synchronous refresh. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

@[macro_inline] def firstRoll (e : ProgramEC P k) (v : Frame m I J C U)
    (x : Files m q J B) (h : x.logical = Trial.History.names m q J B)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.History.beginAt P v.logical) Files.logical c (5*fee B+85) := by
  let z : Queries m I B := ⟨Reader.const ∅,Reader.const ∅⟩
  have hh := hc
  unfold overhead at hh
  rw [Trial.History.beginAt,← h]
  exact ((EF'.bind (e.requests v (by omega))
    (fun a => e.roll z a x hc)).pre (blank _ _ _ _ _ _ (by omega))).mono
      le_rfl (by omega)

@[macro_inline] def beginHistoryRaw (e : ProgramEC P k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B+2*fee B+6 ≤ c := by decide) :
    EF' (Trial.History.beginAt P v.logical) Files.logical c (7*fee B+93) := by
  let a := fee B+1+1
  have hm : AtLeast (Trial.History.beginAt P v.logical).finish (Fintype.card B) :=
    AtLeast.weaken (names_time _ _) (Nat.le_add_right ..)
  let t := c-(2*a+1)
  refine EF'.mono (c:=t+1+a+a) (a:=5*fee B+85+1+1+a+1+a+1) ?_
    (by unfold t a;omega) (by unfold a;omega)
  refine EF'.preparePaid (fun _ => Slots.blank B (∅ : Finset J)) rfl
    (Slots.blank_work _) (Slots.blank_peak _) ?_ hm
  intro F hF
  refine EF'.preparePaid (fun _ => Slots.blank B (∅ : Finset (Line m))) rfl
    (Slots.blank_work _) (Slots.blank_peak _) ?_ hm
  intro D hD
  refine EF'.preparePaid (fun _ => replicateBook D q) rfl (replicateBook_work _ _)
    (replicateBook_ok _ _).2.2 ?_ (AtLeast.weaken (names_time P v.logical) (Nat.le_add_left ..))
  intro y hy
  refine e.firstRoll v ⟨F,y⟩ ?_ (by unfold t a;omega)
  change Trial.Slots.mk (Slots.view id F) (pages y) = _
  rw [hy,(replicateBook_ok _ _).1,hF,hD,Slots.view_blank,Slots.view_blank]
  rfl

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def beginHistoryExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B+2*fee B+6 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.History.Source m I J) K) :=
  (beginHistoryRaw e v hc).run height data

@[noinline, nospecialize] def beginHistoryJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B+2*fee B+6 ≤ c) :
    EF' (Trial.History.beginAt guarded.spec v.logical) Files.logical c (7*fee B+93) :=
  { run := fun height data => beginHistoryExec guarded e v hc height data
    ok := (beginHistoryRaw e v hc).ok
    same := (beginHistoryRaw e v hc).same }

@[macro_inline] def beginHistory (e : ProgramEC P k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B+2*fee B+6 ≤ c := by decide) :
    EF' (Trial.History.beginAt P v.logical) Files.logical c (7*fee B+93) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.History.beginAt g v.logical) Files.logical c (7*fee B+93))
    (fun g e => beginHistoryJob g e v hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
