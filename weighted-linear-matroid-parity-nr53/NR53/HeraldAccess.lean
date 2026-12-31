import NR53.HeraldFields
import NR53.BundleBareRoute

/-! Only three scalar fields are observed by the conditional tests and priority updates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open Front Panel Scope OrderTree Front.Look Splice Recall
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Data F} {p : Tablet F} {b : Directory} {m : Manual F} {h : Splice.Settings F}
  {f f' : LineUp F} {s : ShiftSource F} {z : Pause F} {d : Ids}
  {i j k l t : ℕ}
open Front.Look.ScanEnv
variable {c c' : Reserve.Config F} {g : Splice.Settings F} {d₁ : Ids} {ℓ : ℕ}
  {w : Queue F} {u : Badge} {r : Mem ℕ} {q : Mem Bool}

section

def changeDesk (h : Splice.Settings F) (c : Reserve.Config F) : Splice.Settings F :=
  ((h.1.1,c),h.2)

variable (e : ScanSame c h.1.2)
include e

theorem same_badge (u : Badge) : applies c u = applies h.1.2 u := by
  funext i
  simp only [applies,e.before,e.key]

theorem same_allowed : allowed (rulesOf (changeDesk h c)) = allowed (rulesOf h) := by
  funext i
  simp only [allowed,rulesOf,changeDesk,dispatchFor,e.shape,e.before,e.wide,same_badge e]
  rfl

theorem same_priority (a : Data F) :
    priorityOf a (changeDesk h c) = priorityOf a h := by
  simp only [priorityOf,priorityAt,changeDesk,e.shape]
  apply congrArg (tab 0 _)
  funext i
  simp only [boosted,e.shape,e.before]

theorem same_ready (a : Data F) (f : LineUp F) :
    Splice.ready a (changeDesk h c) f = Splice.ready a h f := by
  simp only [Splice.ready,permit,rulesOf,dispatchFor,changeDesk,e.shape,same_badge e]

theorem same_queue (a : Data F) (f : LineUp F) :
    queueAt a (changeDesk h c) f = queueAt a h f := by
  simp only [queueAt,rest,rulesOf,dispatchFor,changeDesk,e.shape]

theorem same_checks (a : Data F) (f : LineUp F) :
    checkFee a (changeDesk h c) f = checkFee a h f := by
  simp only [checkFee,popFee,rulesOf,dispatchFor,changeDesk,e.shape]

end

/-! The live-order tree and the reservation fan have identical updates under the scalar agreement. -/
section
variable (e : ScanSame c h.1.2)

section

include e

theorem same_marks (f : LineUp F) : marksAt (changeDesk h c) f = marksAt h f := by
  simp only [marksAt,OrderTree.Log.admitMarks,OrderTree.Log.admitBoard,allowEntry,changeDesk,
    OrderTree.Log.extendAt,OrderTree.Log.batch,OrderTree.Log.duo,OrderTree.Log.paint,
    OrderTree.Log.wanted,e.shape,e.before]
  rfl

theorem same_approve (a : Data F) (f : LineUp F) (t : ℕ) (p : Tablet F) (d : Ids) :
    approval a (changeDesk h c) f t p d = approval a h f t p d := by
  simp only [approval,same_marks e,same_queue e]
  simp only [changeDesk,rowAtKey,e.shape]

theorem same_charge (a : Data F) (f : LineUp F) (t : ℕ) :
    acceptFee a (changeDesk h c) f t = acceptFee a h f t := by
  simp only [acceptFee,same_checks e,same_marks e]
  simp only [sideWork,amount,across,changeDesk,e.shape,e.before]

theorem same_fileFee (f : LineUp F) :
    fileFee (changeDesk h c) f = fileFee h f := by
  simp only [fileFee,rowAtKey,changeDesk,e.shape]

end

/-! The queue receives exactly the same signals and inserted entries, including both sides of a broadcast. -/
section

include e

theorem same_signals (w : Queue F) (r : Mem ℕ) (j : ℕ) (m : Inbox) (s : Sides) :
    signals w (rulesOf (changeDesk h c)) r j m s = signals w (rulesOf h) r j m s := by
  simp only [signals,broadcast,contactList,contactAt,same_allowed e]
  simp only [pruned,rulesOf,dispatchFor,changeDesk,e.shape,across]
  rfl

theorem same_accepted (a : Data F) (f : LineUp F) (p : Tablet F) (d : Ids) :
    accepted a (changeDesk h c) f p d = accepted a h f p d := by
  simp only [accepted,Splice.entryAt,same_marks e,same_queue e,same_priority e,same_signals e]

theorem same_wake (a : Data F) (f : LineUp F) :
    reawaken a (changeDesk h c) f = reawaken a h f := by
  simp only [reawaken,changeDesk,e.shape]

theorem same_drop (a : Data F) (f : LineUp F) :
    takeOff a (changeDesk h c) f = takeOff a h f := by
  simp only [takeOff,same_queue e]

theorem same_hop (u : Hop a h f f' t j) : Hop a (changeDesk h c) f f' t j := by
  cases u with
  | ring n v =>
    have m := Hop.ring (a:=a) (h:=changeDesk h c) (f:=f) n v
    rw [same_wake e] at m
    simpa only [changeDesk,e.shape] using m
  | drop n v =>
    have m := Hop.drop (a:=a) (h:=changeDesk h c) (f:=f) n (by rw [same_ready e];exact v)
    rwa [same_drop e,same_checks e] at m
  | accept n v r =>
    rw [← same_approve e] at r
    have m := Hop.accept n (by rw [same_ready e];exact v) r
    rwa [same_accepted e,same_charge e,same_fileFee e] at m

end

/-! The first pass, its replay on the other side and the whole iteration have unchanged lengths and costs. -/
section

include e

theorem same_preview (a : Data F) (b : Directory) (u v : LineUp F) :
    preview a b (changeDesk h c) u v = preview a b h u v := by
  simp only [preview,emit,same_ready e]
  simp only [replay,part,other,across,changeDesk,e.shape]
  rfl

theorem same_work (a : Data F) (b : Directory) (u v : LineUp F) :
    work a b (changeDesk h c) u v = work a b h u v := by
  simp only [work,emit,same_ready e]
  simp only [part,other,across,changeDesk,e.shape]
  rfl

theorem Step.switch (u : Step a b h f f' t j) :
    Step a b (changeDesk h c) f f' t j := by
  obtain ⟨x,y,u,v,m,n,r,z,q,w⟩ := u
  refine ⟨x,y,u,v,same_hop e m,?_,r,z,q,?_⟩
  · rw [same_preview e]
    exact same_hop e n
  rw [same_work e]
  exact w

theorem same_touched (a : Data F) (p : Tablet F) (f : LineUp F) :
    Splice.touched a (changeDesk h c) p f = Splice.touched a h p f := by
  simp only [Splice.touched,readFlags,changeDesk,e.shape]

theorem Route.switch (u : Route a b h p f f' l t j) :
    Route a b (changeDesk h c) p f f' l t j := by
  induction u with
  | stop n => exact .stop n
  | take r _ ih =>
    refine .take ?_ ih
    rw [same_touched e]
    exact r.switch e

theorem same_limit (a : Data F) (f : LineUp F) (n : ℕ) :
    maxTrips a (changeDesk h c) f n = maxTrips a h f n := by
  simp only [maxTrips,limitAt,counter,Reserve.fuel,rulesOf,dispatchFor,changeDesk,e.shape]

end

end

/-! Recover the same seed, prior iteration count, and charge when the controller is changed. -/
def switchManual (m : Manual F) (s : ShiftSource F) : Manual F := ((m.1.1,s),m.2)

theorem same_priorMap (m : Manual F) (s : ShiftSource F) (z : Pause F) (i : ℕ) :
    priorMap (switchManual m s) z i = changeDesk (priorMap m z i) s.1 := rfl

theorem same_unmarked (u : ScanSame c c') (a : Data F) (z : Pause F) (i : ℕ) :
    unmarked a c z i = unmarked a c' z i := by
  simp only [unmarked,seedDesk,activateAt,u.shape,u.key]

theorem same_start (u : ScanSame s.1 m.1.2.1) (a : Data F) (z : Pause F) (i : ℕ) :
    oldStart a (switchManual m s) z i = oldStart a m z i := by
  simp only [oldStart,switchManual,solitary,seedDesk,activateAt,u.shape,u.key]

theorem same_prior_cost (u : ScanSame s.1 m.1.2.1)
    (a : Data F) (z : Pause F) (i ℓ t j : ℕ) :
    priorCost a (switchManual m s) z i ℓ t j = priorCost a m z i ℓ t j := by
  simp only [priorCost,same_start u]
  simp only [lineTime,lineRate,priorMap,switchManual,u.shape]

/-! One program implements the normal branch with any representation satisfying the scalar and transfer equalities. -/
set_option maxHeartbeats 1000000 in
theorem switch_branch (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (PriorInput F × Directory) (Pause F)) (C : ℕ),
      ∀ {a : Data F} {b : Directory} {m : Manual F} {v : Plate F} {ℓ d : ℕ} {y : Pause F} {i : ℕ}
        {f' : LineUp F} {l t j : ℕ} {L : ShiftSource F},
      ScanSame L.1 m.1.2.1 → shiftsOf L = shiftsOf m.1.2 →
      Route a b (priorMap m y i) (unmarked a m.1.2.1 y i).1.1 (unmarked a m.1.2.1 y i) f' l t j →
      a.2.2.1 = shine ℓ v → 1 ≤ m.1.2.1.2.2.2 →
      l ≤ maxTrips a (priorMap m y i) (unmarked a m.1.2.1 y i) d →
      let z := p.run (priorInput a (switchManual m L) v ℓ d y i,b)
      z.1 = renameOutput a m.1.2 f' y.1.1.1.2.1 i ∧
      z.2 ≤ C*priorCost a m y i ℓ t j := by
  obtain ⟨p,C,q⟩ := branch_program F
  refine ⟨p,C,?_⟩
  intro a b m v ℓ d y i f' l t j L eq sh r e u h
  have k : ScanSame L.1 (priorMap m y i).1.2 := eq
  have s : (switchManual m L).1.2.1 = L.1 := rfl
  have p₀ : (switchManual m L).1.2 = L := rfl
  have a₀ : unmarked a (switchManual m L).1.2.1 y i = unmarked a m.1.2.1 y i :=
    same_unmarked eq a y i
  have b₀ := q (m:=switchManual m L) (a:=a) (y:=y) (i:=i) (d:=d) (b:=b)
    (v:=v) (ℓ:=ℓ) (f':=f') (l:=l) (t:=t) (j:=j)
    (by rw [a₀,same_priorMap];exact r.switch k) e (by rw [s,eq.shape];exact u)
    (by rw [a₀,same_priorMap,same_limit k];exact h)
  dsimp only at b₀ ⊢
  rw [same_prior_cost eq,p₀,renameOutput,sh] at b₀
  exact b₀

end NR53.Reserve.Bundle
