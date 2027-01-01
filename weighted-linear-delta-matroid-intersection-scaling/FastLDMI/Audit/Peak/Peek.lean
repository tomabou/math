import FastLDMI.Audit.Peak.Scale
import FastLDMI.Blocking.Pipe.Tier.LiteCacheFlat

/-!
# Selecting the row descriptor before the flat pivot

Cold entries obtain one row pointer from the cache. The warm alternative
accepts any of the installed scalar readers. The value invariant for the
warm pointer is a proof parameter only. A cold entry never reads that row.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable [Fintype X] {q : Room d}
    (s : Domain I) (m : Station.Inbox I K) (warm : X → Input I K)
    (cold : X → Option I) (a b : X)

def peek : Evaluation (Input I K) :=
  match cold a with
  | none => ⟨warm a,[.fetch,.tag,.branch,.fetch,.store]⟩
  | some i =>
    match m i with
    | none => ⟨.zero,[.fetch,.tag,.branch,.load,.fetch,.tag,.branch,.literal]⟩
    | some r => ⟨.paged s r,[.fetch,.tag,.branch,.load,.fetch,.tag,.branch,.load,.store]⟩

omit [DecidableEq K] [Fintype X] in
theorem peek_ok (u : Locker q I K) (h : (warm a).row = u.val a) :
    (peek s m warm cold a).value.row = Station.peekRow s m u cold a ∧
      (peek s m warm cold a).events.length ≤ 9 := by
  simp only [peek,Station.peekRow,Station.openRow]
  cases cold a with
  | none => exact ⟨h,by simp⟩
  | some i =>
    simp only [Station.cacheImage]
    cases m i <;> exact ⟨rfl,by simp⟩

def flatHead (o : Arms.Dag.Order I) (l : List I) : Evaluation K :=
  let p := peek s m warm cold a
  let v := peek s m warm cold b
  let z := quotientAt p.value v.value o l
  ⟨z.value,p.events ++ v.events ++ z.events⟩

omit [Fintype X] in
theorem flatHead_ok (u : Locker q I K) (h : ∀ i, (warm i).row = u.val i)
    (o : Arms.Dag.Order I) (H : Finset I) :
    let t := flatHead s m warm cold a b o (entries o H)
    let z := quotient o H (Station.peekRow s m u cold a) (Station.peekRow s m u cold b)
    t.value = z.value ∧ t.events.length ≤ 18 + z.cost := by
  obtain ⟨v,d⟩ := peek_ok s m warm cold a u (h a)
  obtain ⟨j,l⟩ := peek_ok s m warm cold b u (h b)
  have g := quotientAt_ok (peek s m warm cold a).value (peek s m warm cold b).value o H
  rw [v,j] at g
  refine ⟨g.1,?_⟩
  simp only [flatHead,List.length_append]
  exact Nat.add_le_add (by omega) g.2

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
