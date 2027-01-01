import FastLDMI.Blocking.Pipe.Tier.LiteRestart

/-! Fixed binary search, including a final trial documenting all fresh column addresses. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {code : Controller L₀ W₀ p}

variable {bill₁ bill₂ : Spool.Bill I}
    {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

def locateRun (axis : Axis I) (k : ℕ) (script : Script I K D k W w₀.stack) (limit budget : ℕ)
    (data : List P) : ℕ → ℕ → ℕ → MM.Result (Interrogation I D)
  | 0,lo,_ => ⟨⟨lo,[]⟩,test1 + pass1 + returnArgs 3⟩
  | n+1,lo,hi =>
    if lo < hi then
      let r := restart axis k script limit budget data (midpoint lo hi)
      let ij := Conveyor.choose lo hi r.value.answer
      let v := locateRun axis k script limit budget data n ij.1 ij.2
      ⟨⟨v.value.position,r.value.ledger::v.value.record⟩,searchStep+r.cost+v.cost⟩
    else ⟨⟨lo,[]⟩,searchDone⟩


theorem locateRun_spec (axis : Axis I) (script : Script I K D L₀ W w₀.stack)
    (h : Narrow w₀ L₀ limit xs lo hi index times)
    (e : 0 < limit) (f : totalGas L₀ limit w₀.clock bill ≤ budget)
    (g : ∀ v ∈ times, Range w₀ L₀ limit bill v.1 v.2)
    (v : times.length ≤ fuel) :
    let r := locateRun axis L₀ script limit budget xs fuel lo hi
    r.value.position = index ∧ r.value.record.length = times.length ∧
    (∀ t ∈ r.value.record, Regulated L₀ limit w₀.clock
      (totalGas L₀ limit w₀.clock bill) t) ∧
    r.cost ≤ times.length * testCharge W axis.len xs.length limit w₀.clock
      (totalGas L₀ limit w₀.clock bill) + searchDone := by
  induction h generalizing fuel with
  | leaf =>
    cases fuel <;> simp [locateRun,searchDone,test1,pass1,returnArgs,store1]
  | @next lo hi ok b n u ts z q x ih =>
    cases fuel with
    | zero => simp at v
    | succ fuel =>
      have y : Range w₀ L₀ limit bill b n := g _ (List.mem_cons_self ..)
      obtain ⟨a,_,t,c⟩ := restart_ok axis y e f q script
      obtain ⟨h₁,h₂,h₃,k⟩ := ih (fun j l => g j (List.mem_cons_of_mem _ l))
        (Nat.le_of_succ_le_succ v)
      simp only [locateRun,if_pos z,a,h₁,h₂,List.length_cons]
      refine ⟨trivial,trivial,?_,?_⟩
      · intro j r;rcases List.mem_cons.mp r with rfl|m
        · exact t
        exact h₃ _ m
      rw [Nat.succ_mul]
      unfold testCharge at *
      omega


def decidePrefix (axis : Axis I) (k : ℕ) (script : Script I K D k W w₀.stack) (limit budget : ℕ) (data : List P) : MM.Result (Decision I D) :=
  let n := lengthRun data
  let q := locateRun axis k script limit budget data (n.value+1) 0 (n.value+1)
  let v := restart axis k script limit budget data q.value.position
  ⟨⟨q.value.position,v.value.answer,v.value.cache,v.value.ledger::q.value.record⟩,
    searchSetup + n.cost + q.cost + v.cost⟩



theorem decidePrefix_spec (axis : Axis I) (script : Script I K D L₀ W w₀.stack)
    (t : Test w₀ xs win bill) (p : Served win xs us)
    (e : 0 < limit) (f : totalGas L₀ limit w₀.clock bill ≤ budget) :
    Complete L₀ limit W axis.len us.length w₀.clock win (cutoff win xs us) bill
      (decidePrefix axis L₀ script limit budget us) := by
  obtain ⟨ts,h,d,j⟩ := locate t p L₀ e
  have l := narrow_length h
  obtain ⟨x,m,y,v⟩ := locateRun_spec axis script h e f j
    (show ts.length ≤ us.length+1 by simpa using l)
  obtain ⟨b,n,g,q,k⟩ := final_query L₀ e t p
  obtain ⟨a,z,r,c⟩ := restart_ok axis g e f q script
  simp only [decidePrefix,length_value,x]
  refine ⟨rfl,a,?_,?_,?_,?_⟩
  · rw [z];exact k
  · rw [List.length_cons,m];exact Nat.succ_le_succ d
  · intro u i;rcases List.mem_cons.mp i with rfl|o
    · exact r
    exact y _ o
  exact decision_bound d (length_time us) v c

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

