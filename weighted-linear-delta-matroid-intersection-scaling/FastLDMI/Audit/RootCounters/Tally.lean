import FastLDMI.Audit.RootCounters.Cells

/-!
The tally used by the root selector. Every object of the parent axis
causes a lookup, a single increment and a single-cell replacement.
The old array is consumed. The event record only retains the arithmetic
operands, never an additional copy of any array.
-/

namespace FastLDMI.RootCounters
open Steps.Arithmetic Global LDMI

variable {V : Type} {n : ℕ}

def clearEvents : List V → Sheet
  | [] => []
  | _::l => [(.branch,[]),(.index,[]),(.literal,[0]),(.store,[]),(.jump,[])] ++ clearEvents l

def zeros (v : Axis V) : Calc (V → ℕ) :=
  ⟨fun _ => 0,[(.load,[v.len]),(.allocate,[v.len]),(.index,[0])] ++ clearEvents v.indices⟩

theorem iter_cost (k : ℕ) (l : List V) :
    Scan.Machine.Code.visits (fun _ => k) l = l.length*(k+4) := by
  induction l with
  | nil => simp [Scan.Machine.Code.visits]
  | cons i l ih =>
    rw [Scan.Machine.Code.visits,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem clear_size (l : List V) :
    (clearEvents l).length = l.length*5 ∧ Within n (clearEvents l) := by
  induction l with
  | nil => exact ⟨rfl,by simp [Within,clearEvents]⟩
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,clearEvents,List.length_append,within_join]
    refine ⟨?_,by simp [Within],ih.2⟩
    rw [ih.1,Nat.add_comm]
    rfl

theorem zeros_size (v : Axis V) :
    (enter (zeros v)).record.length = 4+v.len*5 := by
  rw [enter,zeros]
  simp only [List.length_cons,List.length_append,List.length_nil,(clear_size (n:=0) v.indices).1]
  change 3+v.len*5+1 = _
  omega

theorem zeros_ok (v : Axis V) :
    Same (enter (zeros v)) (Pulse.tab v (fun _ => Pulse.ref 0)) := by
  refine ⟨rfl,?_⟩
  rw [zeros_size]
  change _ = 4 + Scan.Machine.Code.visits (fun _ => 1) v.indices
  rw [iter_cost]
  rfl

theorem zeros_safe (v : Axis V) (h : v.len ≤ n) :
    Within n (zeros v).record := by
  unfold zeros
  exact within_join.mpr ⟨by simp [Within,h],(clear_size v.indices).2⟩

/-- Inspect one list node, extract its entry, consult the parent table
and descend. -/
def push : Sheet :=
  [(.tag,[]),(.branch,[]),(.load,[]),(.load,[]),(.load,[]),(.index,[]),(.fetch,[]),(.jump,[])]

/-- Restore the continuation, read a single count, add one, replace
that cell. -/
def increment (x : ℕ) : Sheet :=
  [(.jump,[]),(.load,[]),(.index,[]),(.fetch,[x]),(.jump,[]),
   (.load,[x]),(.literal,[1]),(.arithmetic,[x,1,x+1]),(.jump,[]),
   (.load,[]),(.index,[]),(.load,[x+1]),(.store,[x+1])]

variable [DecidableEq V]

def crawl (m : V → V) (z : V → ℕ) : List V → Calc (V → ℕ)
  | [] => ⟨z,[(.tag,[]),(.branch,[]),(.load,[])]⟩
  | i::l =>
    let j := m i
    let r := crawl m z l
    let x := r.value j
    ⟨Function.update r.value j (x+1),push ++ r.record ++ increment x⟩

theorem crawl_size (m : V → V) (z : V → ℕ) (l : List V) :
    (crawl m z l).record.length = 3+l.length*21 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [crawl,List.length_cons,Nat.succ_mul]
    simp only [List.length_append,push,increment,List.length_cons,List.length_nil,ih]
    omega

theorem crawl_ok (m : V → V) (z : V → ℕ) (l : List V) :
    Same (crawl m z l) (Pulse.roll l (Pulse.read m) z Slate.grow) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    rw [crawl,Pulse.roll]
    simp only [Same,List.length_append,push,increment,List.length_cons,List.length_nil,
      ih.1,ih.2,Slate.grow,Pulse.bind_val,Pulse.bind_time,Pulse.read,Pulse.plus,Pulse.put]
    exact ⟨trivial,trivial⟩

theorem crawl_safe (m : V → V) (l : List V) (h : l.length ≤ n) :
    let r := crawl m (fun _ => 0) l
    (∀ i, r.value i ≤ l.length) ∧ Within n r.record := by
  induction l with
  | nil => simp [crawl,Within]
  | cons i l ih =>
    rw [List.length_cons] at h
    obtain ⟨a,b⟩ := ih (by omega)
    rw [crawl]
    dsimp only
    rw [List.length_cons]
    constructor
    · intro j
      by_cases e : j = m i
      · subst j
        rw [Function.update_self]; exact Nat.succ_le_succ (a _)
      rw [Function.update_of_ne e]
      exact Nat.le_succ_of_le (a j)
    refine within_join.mpr ⟨within_join.mpr ⟨by simp [Within,push],b⟩,?_⟩
    have := a (m i)
    simp [increment,Within];omega

def tally (v : Axis V) (m : V → V) :=
  next (zeros v) fun z => crawl m z v.indices

theorem tally_eq (v : Axis V) (m : V → V) :
    post (tally v m) = Slate.number v v.indices m := by
  apply realize
  unfold tally Slate.number
  rw [entered]
  exact joined (zeros_ok v) (fun _ => crawl_ok ..)

theorem tally_size (v : Axis V) (m : V → V) :
    (post (tally v m)).time = 8+v.len*26 := by
  rw [← show (enter (tally v m)).record.length = (post (tally v m)).time by
    change (tally v m).record.length + 1 = 1+_
    rw [Nat.add_comm]]
  rw [tally,entered]
  simp only [next,List.length_append,List.length_cons,List.length_nil,zeros_size,crawl_size]
  change 4+v.len*5+1+(3+v.len*21) = _
  omega

theorem tally_safe (v : Axis V) (m : V → V) (h : v.len ≤ n) :
    Within n (enter (tally v m)).record ∧ (∀ i, (tally v m).value i ≤ n) := by
  obtain ⟨a,b⟩ := crawl_safe m v.indices h
  exact ⟨within_enter.mpr (within_next.mpr ⟨zeros_safe _ h,b⟩),fun i => (a i).trans h⟩

end FastLDMI.RootCounters
