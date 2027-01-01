import FastLDMI.Audit.CellOrigin.Trace
import FastLDMI.Execution.Subcall.Tape

/-! # Observing a replacement call

The observations in `calls` never enter a continuation. In particular, neither
a clock nor a cost comparison is an input to any of these programs.
-/

namespace FastLDMI.Audit.PrivateBatch
open CellOrigin Subcalls
noncomputable section

variable {A B C O : Type}

def item : Isolated.Piece → Item
  | .single e => .unit e
  | .call p => .expr p

theorem mapped (q : Isolated.Trace A) :
    elapsed (q.items.map item) = q.time := by
  have h : Item.ticks ∘ item = Isolated.Piece.ticks := by
    funext i
    cases i <;> rfl
  simp only [elapsed,List.map_map,h,Isolated.Trace.time]

structure Book (O A : Type) where
  val : A
  tape : Tape
  calls : List O

instance : Bind (Book O) where
  bind p f :=
    let q := f p.val
    ⟨q.val,p.tape ++ units [.jump] ++ q.tape,p.calls ++ q.calls⟩

def paid (p : Pulse A) : Book O A := ⟨p.val,eval p,[]⟩

def send (run : O → Isolated.Trace B) (o : O) : Book O B :=
  let q := run o
  ⟨q.val,q.items.map item,[o]⟩

def branch (o : Option A) (l : Unit → Book O B) (r : A → Book O B) : Book O B :=
  let p := match o with
    | none => l ()
    | some a => r a
  ⟨p.val,units [.tag,.branch,.load] ++ p.tape,p.calls⟩

theorem next_val (p : Book O A) (f : A → Book O B) :
    (p >>= f).val = (f p.val).val := rfl

theorem next_calls (p : Book O A) (f : A → Book O B) :
    (p >>= f).calls = p.calls ++ (f p.val).calls := rfl

theorem next_time (p : Book O A) (f : A → Book O B) :
    elapsed (p >>= f).tape = elapsed p.tape + 1 + elapsed (f p.val).tape := by
  change elapsed (p.tape ++ units [.jump] ++ (f p.val).tape) = _
  rw [append,append,count_units]
  rfl

/-- This sum occurs solely in comparisons with an earlier program. -/
def saved (δ : O → ℕ) (l : List O) := (l.map δ).sum

theorem saved_append (δ : O → ℕ) (l r : List O) :
    saved δ (l ++ r) = saved δ l + saved δ r := by
  simp [saved]

def Correct (δ : O → ℕ) (q : Book O A) (p : Pulse A) : Prop :=
  q.val = p.val ∧ elapsed q.tape + saved δ q.calls = p.time

variable {δ : O → ℕ}

theorem kept (p : Pulse A) : Correct δ (paid p) p :=
  ⟨rfl, (Nat.add_zero _).trans (count_eval p)⟩

theorem sent (run : O → Isolated.Trace B) (old : O → Pulse B) (o : O)
    (h : Isolated.Fits (run o) (old o)) :
    Correct (fun i => (old i).time - (run i).time) (send run o) (old o) := by
  refine ⟨h.1,?_⟩
  simp only [send,mapped,saved,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  exact Nat.add_sub_of_le h.2

theorem Correct.seq {q : Book O A} {p : Pulse A} (h : Correct δ q p)
    {f : A → Book O B} {g : A → Pulse B} (k : ∀ a, Correct δ (f a) (g a)) :
    Correct δ (q >>= f) (p >>= g) := by
  simp only [Correct,next_val,next_time,next_calls,Pulse.bind_val,Pulse.bind_time,h.1,
    saved_append]
  exact ⟨(k _).1,by have := h.2; have := (k p.val).2; omega⟩

theorem Correct.ref {x : A} {y : B} {f : A → Book O C} {g : B → Pulse C}
    (k : Correct δ (f x) (g y)) :
    Correct δ (paid (Pulse.ref x) >>= f) (Pulse.ref y >>= g) := by
  simp only [Correct,next_val,next_time,next_calls,Pulse.bind_val,Pulse.bind_time,
    paid,count_eval,Pulse.ref_val,Pulse.ref_time,List.nil_append]
  exact ⟨k.1,by rw [Nat.add_assoc,k.2]⟩

theorem cases_correct (o : Option A) {f : Unit → Book O B} {g : Unit → Pulse B}
    {l : A → Book O B} {r : A → Pulse B} (h : Correct δ (f ()) (g ()))
    (k : ∀ a, Correct δ (l a) (r a)) :
    Correct δ (branch o f l) (Pulse.cases o g r) := by
  cases o with
  | none =>
    refine ⟨h.1,?_⟩
    change elapsed (units [.tag,.branch,.load] ++ (f ()).tape) + _ = 3 + (g ()).time
    rw [append,count_units,Nat.add_assoc]
    exact congrArg (3 + ·) h.2
  | some a =>
    refine ⟨(k a).1,?_⟩
    change elapsed (units [.tag,.branch,.load] ++ (l a).tape) + _ = 3 + (r a).time
    rw [append,count_units,Nat.add_assoc]
    exact congrArg (3 + ·) (k a).2

end
end FastLDMI.Audit.PrivateBatch
