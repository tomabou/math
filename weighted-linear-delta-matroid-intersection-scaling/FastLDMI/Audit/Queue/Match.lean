import FastLDMI.Audit.Queue.Links

/-! # Exact charges of the guard by recursive simulation -/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

variable {K T S : Type} [Field K] {a n : ℕ} {δ : MM.Bank}
    {op : Machine T S a K} {L M : Clock.Queue T a K} {Y Z : Msg a K} {x : S}


variable {f g : Solver T S a K}

set_option maxHeartbeats 26000
theorem calls_exact (t : δ.Good)
    (l : Agrees f g (halves L).val.1) (r : Agrees f g (halves L).val.2)
    (e : Y.length = (raw (halves L).val.1).length + (raw (halves L).val.2).length)
    (n : ℕ) :
    callPair δ f L Y x =
      (do let _ ← Pulse.ref n; divideQ δ g (halves L) Y x) := by
  rw [← pinned_eq]
  have u := both_exact (x:=x) t l r e
  apply same <;>
    simp only [pinned,divideQ,Pulse.bind_val,Pulse.bind_time,Pulse.ref_time,Pulse.fst,Pulse.snd,u]

theorem two_exact (t : δ.Good) (i j : Job T a K) (L : Clock.Queue T a K)
    (l : Agrees f g (halves (i::j::L)).val.1)
    (r : Agrees f g (halves (i::j::L)).val.2)
    (e : Y.length = (raw (halves (i::j::L)).val.1).length +
      (raw (halves (i::j::L)).val.2).length)
    (n : ℕ) :
    dispatch δ op f (i::j::L) Y x =
      router op (i::j::L) Y x n (fun _ => divideQ δ g (halves (i::j::L)) Y x) := by
  unfold dispatch
  rw [calls_exact (x:=x) t l r e n]
  rfl

theorem exact_run (t : δ.Good) (op : Machine T S a K)
    (c : L.length ≤ 2^n) : Agrees (run δ op) (walk δ op (n+1)) L := by
  induction n generalizing L with
  | zero =>
    intro Y x _
    rw [run_step,Clock.walk]
    cases L with
    | nil => simp only [dispatch,gate,router,Pulse.inspect]
    | cons j L =>
      cases L with
      | nil => simp only [dispatch,gate,router,Pulse.inspect]
      | cons => simp at c
  | succ n ih =>
    intro Y x h
    rw [run_step,Clock.walk]
    cases L with
    | nil => simp only [dispatch,gate,router,Pulse.inspect]
    | cons j L =>
      cases L with
      | nil => simp only [dispatch,gate,router,Pulse.inspect]
      | cons i L =>
        have a := (halves_ok (by simp) c).1
        have e := congrArg (fun l => (raw l).length) a.split
        simp only [raw_append,List.length_append] at e
        exact two_exact t j i L (ih a.left_le) (ih a.right_le) (h.trans e.symm) _

def solve (δ : MM.Bank) (op : Machine T S a K) (L : Clock.Queue T a K) (x : S) := do
  let Y ← one L
  let z ← run δ op L Y x
  Pulse.fst z

theorem solve_exact (t : δ.Good) (op : Machine T S a K)
    (c : L.length ≤ 2^n) (x : S) :
    solve δ op L x = Clock.execute δ op (n+1) L x := by
  have e := exact_run t op c (one L).val x (by rw [(one_ok L).1])
  unfold solve Clock.execute
  refine plug rfl ?_
  rw [e]

end
end FastLDMI.Audit.Queue
