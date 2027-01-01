import FastLDMI.Blocking.Pipe.Tier.LiteStages

/-! Run the source test with a physical-column mark for every emitted answer, even a zero output. The mark is present before the next scheduler checkpoint. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {μ : List X} {p : Ports X} {hs : List (Finset I)} {q : Memo.Link X I K}
    {D : Type} {asks : List (Bid D I K)} {out : Ending D q}
    {R : Finset I} {hit : Bool} {cap width quota : ℕ} {σ : ℕ → X}
    {x₀ y₀ : Spool.Bill I} {r : q.Queue} {z : ℕ}

def signal (o : Arms.Dag.Order I) (S : Finset I) :
    Spool.Driver I (Mail X I K) Unit (Option (Mail X I K))
  | none => .need some
  | some j =>
    if wins (source o S j.y j.x)
    then .give ⟨some (),none,true⟩ none
    else .give ⟨none,none,true⟩ none

def sink (o : Arms.Dag.Order I) (S : Finset I) : Assembly I (Mail X I K) :=
  mount (signal o S) none ⟨Unit,.endpt,()⟩

def markTime (x : Spool.Bill I) (n : ℕ) : Spool.Bill I := {x with full := x.full+n}

theorem markTime_join (x y : Spool.Bill I) (n : ℕ) :
    x.join (markTime y n) = markTime (x.join y) n := by
  simp [markTime,Spool.Bill.join,Nat.add_assoc]

theorem markTime_source (n : ℕ) :
    markTime (sourceBill (I:=I) n) n = markedBill n := by simp [markTime,sourceBill,markedBill]

theorem markTime_succ (n : ℕ) :
    markedBill (I:=I) (n+1) = Spool.Bill.tick.join
      ((Pulse.mk (I:=I) (none : Option Unit) none true).bill.join (markedBill n)) := by
  simp [markedBill,Spool.Bill.tick,Spool.Bill.join,Pulse.bill];omega

theorem charged_scan {u v : (Memo.Link.bottom (K:=K) (X:=X) o S).Queue}
    {letters : List (Mail X I K)}
    (p : Transcript (Memo.Link.bottom o S).child Journal.serial u letters v R hit) :
    Spool.Row (signal o S) none letters (ending hit) hit (markedBill letters.length) := by
  induction p with
  | stop => exact .wait rfl
  | @won u v t a x y p R g =>
    have e : wins (source o S y x) = true := by rw [←g.2.2.1];rfl
    rw [List.length_singleton,markTime_succ]
    refine .take (f:=some) rfl ?_
    have z : (Pulse.mk (I:=I) (none : Option Unit) none true).bill.join (markedBill 0) =
        (Pulse.mk (some ()) none true).bill := by simp [Spool.Bill.join,markedBill,Pulse.bill]
    rw [z]
    exact Spool.Row.hit (t:=none) (by simp [signal,e]) rfl
  | @pass u v w t a x y W R ms U z g r ih =>
    have e : wins (source o S y x) = false := by rw [←g.2.2.1];rfl
    rw [List.length_cons,markTime_succ]
    exact .take (f:=some) rfl (.give (e:=⟨none,none,true⟩) (by simp [signal,e]) ih)
  | pad _ _ ih => exact ih

theorem charged_row {s : (Memo.Link.bottom (K:=K) (X:=X) c.row S).Queue}
    (h : Transcript (Memo.Link.bottom c.row S).child Journal.serial
      (Memo.Link.bottom c.row S).first s.log s R hit) :
    Test (sink c.row S) s.log hit (markTime (sourceBill s.serial) s.serial) := by
  rw [markTime_source,←Spool.Bill.join_empty (markedBill s.serial)]
  refine mount_test (charged_scan (u:=(Memo.Link.bottom c.row S).first) (v:=s) h) ?_
  cases hit with
  | true => exact EndTrace.hot
  | false => exact EndTrace.cold

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

