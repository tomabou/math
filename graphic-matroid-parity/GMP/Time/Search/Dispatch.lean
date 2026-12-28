import UMP.HIRoundCount
import UMP.HIRoundScan
import GMP.Time.Search.Priority

/-!
# Replacing a dense, changing scan by ordered events

The dispatch loop below does no traversal of the slot grid. Its fuel
is only a stopping guard. One pop is performed per live update and
one on the final return. The store may include changing queues and
auxiliary data that are absent from the mathematical search state.
-/

namespace GMP.Search

open UMP.HI

namespace Ordered

variable {K S V Q : Type}

/-- This list scan is used only in the proof. -/
def scan (f : K → S → Result S V) : List K → S → Result S V
  | [], s => .done s
  | k :: xs, s => (f k s).next (scan f xs)

theorem scan_append (f : K → S → Result S V) (xs ys : List K) (s : S) :
    scan f (xs ++ ys) s = (scan f xs s).next (scan f ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,scan]
    cases f x s with
    | done t => exact ih t
    | hit => rfl

theorem scan_single (f : K → S → Result S V) (x : K) (s : S) :
    scan f [x] s = f x s := by
  rw [scan]
  cases f x s <;> rfl

theorem scan_range (f : K → S → Result S V) (keys : ℕ → List K) (n : ℕ) (s : S) :
    scan f ((List.range n).flatMap keys) s =
      sweep (fun i => scan f (keys i)) n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,scan_append,ih,sweep]

/-- The state seen by the ordered mathematical scan. -/
structure Grid (K S V : Type) where
  keys : List K
  live : S → K → Prop
  act : K → S → Result S V
  inv : S → Prop

/-- The state of the actual dispatcher need only refine the mathematical
state after each step. In particular pop can drain obsolete reservations. -/
structure Machine (K Q V : Type) where
  pop : Q → Option K × Q
  act : K → Q → Result Q V

/-- Counts pops, including the final one. Running time spent *inside*
pop and act is accounted for separately. -/
def Machine.run (M : Machine K Q V) : ℕ → Q → Meter.Scored Q V
  | 0, q => (.done q, 0)
  | n+1, q =>
    match M.pop q with
    | (none,t) => (.done t, 1)
    | (some k,t) => Meter.seq (M.act k t, 1) (M.run n)

/-- A successful hit preserves its exact state, day and endpoints. -/
def observe (view : Q → S) : Result Q V → Result S V
  | .done t => .done (view t)
  | .hit t k u v => .hit (view t) k u v

variable [LinearOrder K] (A : Grid K S V)

def Grid.First (s : S) (k : K) := A.live s k ∧ ∀ j, A.live s j → k ≤ j

/-- For the ordered HI loops, the cursor lemmas give exactly this
advance condition, including discoveries of new same-day positions. -/
structure Grid.Law : Prop where
  sorted : A.keys.Pairwise (· < ·)
  covered : ∀ {s k}, A.inv s → A.live s k → k ∈ A.keys
  miss : ∀ {s k}, A.inv s → k ∈ A.keys → ¬A.live s k → A.act k s = .done s
  advance : ∀ {s k t}, A.inv s → A.First s k → A.act k s = .done t →
    A.inv t ∧ ∀ j, A.live t j → k < j

/-- The pop contract asks for the first live key only. It never asks
for a list of all live pairs. A hit ends the search immediately. -/
structure Refines (M : Machine K Q V) (view : Q → S) (valid : Q → Prop) : Prop where
  quiet : ∀ {q t}, valid q → A.inv (view q) → M.pop q = (none,t) →
    view t = view q ∧ valid t ∧ ∀ j, ¬A.live (view q) j
  select : ∀ {q t k}, valid q → A.inv (view q) → M.pop q = (some k,t) →
    A.First (view q) k ∧ observe view (M.act k t) = A.act k (view q) ∧
      valid (M.act k t).state

variable {A} {M : Machine K Q V} {view : Q → S} {valid : Q → Prop}

private theorem Refines.suffix (R : Refines A M view valid) (L : A.Law)
    (xs : List K) (q : Q) (n : ℕ) (fuel : xs.length < n)
    (sorted : xs.Pairwise (· < ·)) (sub : ∀ k ∈ xs, k ∈ A.keys)
    (suffix : ∀ k ∈ xs, ∀ j ∈ A.keys, k < j → j ∈ xs)
    (all : ∀ j, A.live (view q) j → j ∈ xs)
    (good : valid q) (inv : A.inv (view q)) :
    observe view (M.run n q).1 = scan A.act xs (view q) ∧ valid (M.run n q).1.state := by
  induction xs generalizing q n with
  | nil =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ fuel).elim
    | succ n =>
      rw [Machine.run]
      cases e : M.pop q with
      | mk key t =>
        cases key with
        | none =>
          obtain ⟨he,hv,_⟩ := R.quiet good inv e
          exact ⟨congrArg Result.done he,hv⟩
        | some k =>
          have live := (R.select good inv e).1.1
          exact (List.not_mem_nil (all k live)).elim
  | cons k xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
    have sub' : ∀ a ∈ xs, a ∈ A.keys := fun a h => sub a (List.mem_cons_of_mem _ h)
    have suffix' : ∀ a ∈ xs, ∀ j ∈ A.keys, a < j → j ∈ xs := by
      intro a ha j hj gt
      have mem := suffix _ (List.mem_cons_of_mem k ha) j hj gt
      exact (List.mem_cons.mp mem).resolve_left ((before a ha).trans gt).ne'
    rw [scan]
    by_cases hk : A.live (view q) k
    · cases n with
      | zero => exact (Nat.not_lt_zero _ fuel).elim
      | succ n =>
        rw [Machine.run]
        cases e : M.pop q with
        | mk key t =>
          cases key with
          | none => exact ((R.quiet good inv e).2.2 k hk).elim
          | some j =>
            obtain ⟨first,he,hv⟩ := R.select good inv e
            have eq : j = k := by
              rcases List.mem_cons.mp (all j first.1) with rfl | h
              · rfl
              exact ((before _ h).not_ge (first.2 k hk)).elim
            subst j
            rw [← he]
            dsimp only
            cases act : M.act k t with
            | hit =>
              rw [act] at hv
              exact ⟨rfl,hv⟩
            | done z =>
              rw [act] at he hv
              obtain ⟨inv',later⟩ := L.advance inv first he.symm
              have all' : ∀ j, A.live (view z) j → j ∈ xs := by
                intro j hj
                have gt := later j hj
                have member := L.covered inv' hj
                have old : j ∈ k :: xs := by
                  -- The suffix retains every later key, including
                  -- newly populated slots.
                  exact suffix k List.mem_cons_self j member gt
                exact (List.mem_cons.mp old).resolve_left gt.ne'
              exact ih z n (by simpa using fuel) tail sub' suffix' all' hv inv'
    · rw [L.miss inv (sub k List.mem_cons_self) hk]
      have all' : ∀ j, A.live (view q) j → j ∈ xs := by
        intro j hj
        exact (List.mem_cons.mp (all _ hj)).resolve_left (fun h => hk (h ▸ hj))
      exact ih q n (by simp only [List.length_cons] at fuel; omega) tail sub' suffix' all' good inv

/-- The live dispatcher and the dense sweep agree literally, including
the first hit. The fuel bound need only exceed the size of the grid. -/
theorem Refines.correct (R : Refines A M view valid) (L : A.Law)
    {n : ℕ} {q : Q} (fuel : A.keys.length < n) (good : valid q) (inv : A.inv (view q)) :
    observe view (M.run n q).1 = scan A.act A.keys (view q) ∧ valid (M.run n q).1.state :=
  R.suffix L A.keys q n fuel L.sorted (fun _ h => h) (fun _ _ _ h _ => h)
    (fun _ h => L.covered inv h) good inv

/-- A potential for successful changes. Positive returns leave the
potential unchanged. -/
def Grid.Decreases (A : Grid K S V) (remaining : S → ℕ) : Prop :=
  ∀ ⦃s k⦄, A.inv s → A.First s k →
    match A.act k s with
    | .done t => remaining t < remaining s
    | .hit t _ _ _ => remaining t ≤ remaining s

/-- The cost of the dispatch loop telescopes even when an event during
the scan creates many new candidates. -/
theorem Refines.pops (R : Refines A M view valid) (L : A.Law)
    {remaining : S → ℕ} (dec : A.Decreases remaining)
    (n : ℕ) {q : Q} (good : valid q) (inv : A.inv (view q)) :
    (M.run n q).2 + remaining (view (M.run n q).1.state) ≤ 1 + remaining (view q) := by
  induction n generalizing q with
  | zero => simp [Machine.run,Result.state]
  | succ n ih =>
    rw [Machine.run]
    cases e : M.pop q with
    | mk key t =>
      cases key with
      | none =>
        have := (R.quiet good inv e).1
        simp only [Result.state,this,le_refl]
      | some k =>
        obtain ⟨first,he,hv⟩ := R.select good inv e
        have lower := dec inv first
        rw [← he] at lower
        dsimp only
        cases act : M.act k t with
        | hit z j u v =>
          rw [act] at lower
          exact Nat.add_le_add_left lower 1
        | done z =>
          rw [act] at he hv lower
          have inv' := (L.advance inv first he.symm).1
          have cost := ih (q := z) hv inv'
          change remaining (view z) < remaining (view q) at lower
          change 1 + (M.run n z).2 + remaining (view (M.run n z).1.state) ≤ _
          omega

end Ordered
end GMP.Search
