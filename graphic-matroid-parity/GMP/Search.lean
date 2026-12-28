import GMP.Policy
import UMP.HIMergeSolver

/-!
# Search from an actual incidence matrix

This file instantiates the partial and terminal searches of the driver with
the deterministic HI implementation from Matoya's pinned development. The
partial search certifies both the returned length and the lower bound at a
miss. A freeze at a valid layer produces the price certificate on the real
execution. No hypothesis about a search oracle is needed.

The serial refinement below is useful for testing the search and the driver.
It rebuilds after each gain, so its run time is separate from the sparse
batched analysis.
-/

namespace GMP.Search

open UMP UMP.HI.Reverse Driver

variable {F : Type} [Field F] [DecidableEq F] {n m k : ℕ}
    {A : PairMatrix F n m} {s : Selection m}

/-- Run exactly the requested prefix unless a contact ends it earlier. -/
def runUntil (A : PairMatrix F n m) (s : Selection m) (k : ℕ) : Option (Selection m) :=
  match (execute A s (2*m+n) k).1 with
  | .done _ => none
  | .hit t _ x y => some (project s t x y)

theorem prefix_spec (hs : Independent A s) (k : ℕ) :
    match runUntil A s k with
    | none => Lower A s (Driver.dist k)
    | some v => Shortest A s v ∧ distance s v < Driver.dist k := by
  have bound := Nat.le_add_right (2*m) n
  unfold runUntil
  cases e : (execute A s (2*m+n) k).1 with
  | done t =>
    have hp := (execute_frozen hs bound k).2
    rw [e] at hp
    have ready : Layers.Ready A k s := hp.2.2.2.2
    exact ⟨hs, ready.2⟩
  | hit t j x y =>
    have hj := (hit_ready hs bound e).1
    have hd : distance s (project s t x y) = 2*j+1 := (hit_shape hs bound e).2
    exact ⟨project_shortest hs bound e, hd.trans_lt (by unfold Driver.dist; omega)⟩

/-- The real frozen state has a clock, inspected and feasible prices, and
an exact exchange certificate for every proposal. -/
theorem freeze (hs : Lower A s (Driver.dist k)) :
    ∃ t, (execute A s (2*m+n) k).1 = .done t ∧ Pause A s (2*m+n) k t := by
  have bound := Nat.le_add_right (2*m) n
  cases e : (execute A s (2*m+n) k).1 with
  | done t =>
    have hp := (execute_frozen hs.feasible bound k).2
    rw [e] at hp
    exact ⟨t, rfl, hp⟩
  | hit t j x y =>
    have hj := (hit_ready hs.feasible bound e).1
    have hd : distance s (project s t x y) = 2*j+1 := (hit_shape hs.feasible bound e).2
    have lb := hs.length _ (project_shortest hs.feasible bound e).1
    rw [hd] at lb
    unfold Driver.dist at lb
    omega

/-- The last phase can stop at round floor(n/2), also for odd n. -/
def next (A : PairMatrix F n m) (s : Selection m) := runUntil A s (n/2)

theorem spec (A : PairMatrix F n m) : Serial.Exact A (next A) := by
  intro s hs
  have h := prefix_spec hs (n/2)
  unfold next
  cases hp : runUntil A s (n/2) with
  | none =>
    rw [hp] at h
    change Lower A s (Driver.dist (n/2)) at h
    have rd : Layers.Ready A (n/2) s := ⟨h.feasible, h.length⟩
    exact (optimal_iff_no_gain hs).mp (rd.optimal (by simp only [Layers.skip, decide_eq_true_eq]; omega))
  | some t =>
    rw [hp] at h
    exact h.1

/-- A fresh exact check at the end of an underfilled batch. -/
def check (A : PairMatrix F n m) (k : ℕ) (s : Selection m) := (runUntil A s (k+1)).isSome

theorem check_spec (hs : Lower A s (Driver.dist k)) :
    check A k s = true ↔ Hit A k s := by
  have h := prefix_spec hs.feasible (k+1)
  unfold check
  cases hp : runUntil A s (k+1) with
  | none =>
    rw [hp] at h
    change Lower A s (Driver.dist (k+1)) at h
    refine iff_of_false (by simp) ?_
    rintro ⟨t, ht, hd⟩
    have := h.length t ht
    unfold Driver.dist at *
    omega
  | some t =>
    rw [hp] at h
    change Shortest A s t ∧ distance s t < Driver.dist (k+1) at h
    have g := h.1.1
    have lo := hs.length t g
    have hi := h.2
    have odd := g.length
    refine iff_of_true rfl ⟨t, g, ?_⟩
    unfold Driver.dist at *
    omega

/-- Plug the real partial and last searches into any batched implementation. -/
def withTables (A : PairMatrix F n m) (table : ℕ → Selection m → Outcome m) : Engine m :=
  ⟨table, check A, next A⟩

theorem withTables_contract {table : ℕ → Selection m → Outcome m}
    (ht : ∀ j u, Lower A u (Driver.dist j) →
      TableLaw A (Policy.K n j) (Policy.cap n j) j u (table j u)) :
    Contract A (Policy.K n) (Policy.cap n) (withTables A table) :=
  ⟨Policy.cap_pos n, ht, fun _ _ h => check_spec h, spec A⟩

/-- Serial gains implement the same table interface on the semantic level. -/
def serialTable (A : PairMatrix F n m) (j : ℕ) := Serial.fill (next A) j (Policy.cap n j)

def runSerial (G : Instance (Fin n) (Fin m)) :=
  Driver.run (withTables G.matrix (serialTable G.matrix)) n
    (greedy (rankTest G.matrix) (List.finRange m) ∅)

theorem replay (G : Instance (Fin n) (Fin m)) :
    Replay G.matrix (Policy.K n) (Policy.cap n)
      (greedy (rankTest G.matrix) (List.finRange m) ∅) (runSerial G) :=
  run_spec (withTables_contract (table := serialTable G.matrix)
    (fun _ _ hs => (Serial.fill_spec (spec G.matrix) hs _).table _))
    (greedy_start (fun _ => rankTest_iff))

/-- Includes canonicalization and lifting of original labels. -/
def solve (G : Instance (Fin n) (Fin m)) : Selection m :=
  G.preprocess (fun _ _ H => (runSerial H).answer)

/-- An actual deterministic solver for every finite labelled instance. -/
theorem maximum (G : Instance (Fin n) (Fin m)) : G.Maximum (solve G) := by
  apply Instance.preprocess_maximum
  intro a b _ _ _ _ H
  exact (H.maximum_iff_optimal _).mpr (replay H).optimal

end GMP.Search
