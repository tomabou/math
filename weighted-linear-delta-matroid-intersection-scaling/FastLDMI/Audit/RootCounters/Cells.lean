import FastLDMI.Execution.Control.Seek
import FastLDMI.Platter.Due

/-!
Scalar instructions inside the concrete root selector. A call and a
transfer each contribute their own jump. A multiplication reads two
integer operands, multiplies once and writes one scalar. No operation
on an array is embedded in these instructions.
-/

namespace FastLDMI.RootCounters
open Steps Steps.Arithmetic

variable {A B : Type} {u : ℕ}

def enter (x : Calc A) : Calc A :=
  ⟨x.value, (.jump,[]) :: x.record⟩

def next (x : Calc A) (f : A → Calc B) : Calc B :=
  let y := f x.value
  ⟨y.value,x.record ++ [(.jump,[])] ++ y.record⟩

def post (x : Calc A) : Pulse A :=
  Pulse.invoke ⟨x.value,x.record.length⟩

def Same (x : Calc A) (r : Pulse A) :=
  x.value = r.val ∧ x.record.length = r.time

theorem realize {x : Calc A} {r : Pulse A} (h : Same (enter x) r) : post x = r := by
  have hv : (post x).val = r.val := h.1
  have ht : (post x).time = r.time := by
    change 1+x.record.length = _
    rw [Nat.add_comm]
    exact h.2
  generalize post x = p at hv ht ⊢
  cases p
  cases r
  cases hv
  cases ht
  rfl

theorem entered (x : Calc A) (f : A → Calc B) :
    enter (next x f) = next (enter x) f := rfl

theorem joined {x : Calc A} {r : Pulse A} {f : A → Calc B} {q : A → Pulse B}
    (h : Same x r) (g : ∀ i, Same (f i) (q i)) :
    Same (next x f) (r >>= q) := by
  simp only [Same,next,List.length_append,List.length_cons,List.length_nil,
    h.1,h.2,(g r.val).1,(g r.val).2,Pulse.bind_val,Pulse.bind_time]
  exact ⟨trivial,trivial⟩

theorem within_next {x : Calc A} {f : A → Calc B} :
    Within u (next x f).record ↔ Within u x.record ∧ Within u (f x.value).record := by
  simp only [next,within_join]
  have k : Within u [(.jump,[])] := by simp [Within]
  simp [k]

theorem within_enter {x : Calc A} :
    Within u (enter x).record ↔ Within u x.record := by
  change Within u ([(.jump,[])] ++ x.record) ↔ _
  have k : Within u [(.jump,[])] := by simp [Within]
  rw [within_join, and_iff_right k]

theorem counted (x t : ℕ) :
    Same (enter (powerRun x t)) (Pulse.invoke (MM.Bank.repeated x t)) :=
  ⟨(power_agrees _ _).1, by
    change (powerRun x t).record.length+1 = 1+_
    rw [(power_agrees _ _).2,Nat.add_comm]⟩

theorem located (r L x N : ℕ) :
    Same (enter (seekRun r L x N)) (Pulse.invoke (MM.Bank.seek r L x N)) :=
  ⟨(seek_agrees ..).1, by
    change (seekRun r L x N).record.length+1 = 1+_
    rw [(seek_agrees ..).2,Nat.add_comm]⟩

def product (x y : ℕ) : Calc ℕ :=
  ⟨x*y,[(.load,[x]),(.load,[y]),(.arithmetic,[x,y,x*y]),(.store,[x*y])]⟩

theorem times (x y : ℕ) : Same (enter (product x y)) (Platter.times x y) :=
  ⟨rfl,rfl⟩

theorem product_within {x y : ℕ} (a : x ≤ u) (b : y ≤ u) (c : x*y ≤ u) :
    Within u (product x y).record := by
  simp [product,Within,a,b,c]

def less (x y : ℕ) : Calc Bool :=
  ⟨decide (x < y),[(.load,[x]),(.load,[y]),(.compare,[x,y])]⟩

def atMost (x y : ℕ) : Calc Bool :=
  ⟨decide (x ≤ y),[(.load,[x]),(.load,[y]),(.compare,[x,y])]⟩

def both (x y : Bool) : Calc Bool :=
  ⟨if x then y else false,[(.load,[]),(.branch,[]),(if x then .load else .literal,[])]⟩

theorem strict (x y : ℕ) : Same (less x y) (Pulse.lt x y) := ⟨rfl,rfl⟩
theorem weak (x y : ℕ) : Same (atMost x y) (Pulse.le x y) := ⟨rfl,rfl⟩
theorem together (x y : Bool) : Same (both x y) (Pulse.both x y) := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem less_within {x y : ℕ} (a : x ≤ u) (b : y ≤ u) : Within u (less x y).record := by
  simp [less,Within,a,b]
theorem atMost_within {x y : ℕ} (a : x ≤ u) (b : y ≤ u) : Within u (atMost x y).record := by
  simp [atMost,Within,a,b]
theorem both_within (x y : Bool) : Within u (both x y).record := by
  simp [both,Within]

end FastLDMI.RootCounters
