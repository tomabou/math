import GMP.Time.Search.Lift
import GMP.Search

/-!
# Refinement to the HI search on the actual input

These lemmas fix the mathematical reference execution, including the
padded universe, entrance choices and the time of the first hit. The
observations converting a numeric result to an HI state or a set are
used in the specification only. Materializing a requested set or a
frozen table is a separate operation.
-/

namespace GMP.Search.Ordered.Input

open UMP UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Cover

variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ} (A : PairMatrix F n m)
  (s : UMP.Selection m)

abbrev Node (n m : ℕ) := Dictionary.Vertex m n (2*m+n+1)

def config := setup s (Blocks.active A s) (2*m+n)

def machine := (config A s).model (F := F)

def initial := (config A s).start (chartAt A s (2*m+n))

def valid := (config A s).Context ((config A s).History (chartAt A s (2*m+n)))

theorem initial_ok : valid A s (initial A s) :=
  ⟨(seed (N := 2*m+n) (Blocks.table A s)).history,setup_supply _ _ _,.start _ _,.start _ _⟩

theorem initial_ready : (machine A s).Ready (valid A s) 0 (initial A s) := by
  refine Model.initial (initial_ok A s) ?_
  have core : (config A s).Local (initial A s) := (initialized A s (2*m+n)).1
  exact (Model.Bins.of_table (m := machine A s) (t := initial A s) rfl core.good le_rfl
    (fun _ _ h => (List.getElem?_eq_some_iff.mp h).choose)).fits core.bi (fun _ _ => edge_iff)

variable {A s}

theorem invariant (hs : Independent A s) : (config A s).Invariant (valid A s) := by
  have bank : (config A s).Bank := setup_bank (Nat.le_add_right _ _)
  have ne : ∀ y ∈ (config A s).input, (config A s).mate y ≠ y :=
    fun y hy => (setup_lines.distinct y hy).symm
  exact ((input_rankRules hs (Nat.le_add_right _ n)).search bank ne setup_lines.inv).invariant bank ne

theorem law (hs : Independent A s) : (machine A s).Law (valid A s) :=
  (invariant hs).paths.updates.law

theorem rounds_eq (hs : Independent A s) (k : ℕ) :
    (machine A s).rounds k (initial A s) = (execute A s (2*m+n) k).1 :=
  (metered_input hs (Nat.le_add_right _ n) k).1.symm

def answer (s : UMP.Selection m) (z : Result (State (Node n m) F) (Node n m)) :
    Option (UMP.Selection m) :=
  match z with
  | .done _ => none
  | .hit t _ x y => some (project s t x y)

variable {Q X Y : Type} {E : Rounds Q X Y ℕ} {read : ℕ → Node n m}
  {R : (E.lift read).Realization (machine A s) (valid A s)}
  {credit : Q → ℕ} {allow : ℕ} {q : Q}

def observeRun (R : (E.lift read).Realization (machine A s) (valid A s))
    (z : Marked Q ℕ) := observe R.view (Device.decode (marked read z))

def dimensions (A : PairMatrix F n m) (s : UMP.Selection m) : Dims :=
  ((machine A s).width,(machine A s).inputs)

/-- Correctness and the scalar cost certificate for a numeric run. -/
theorem measured (legal : E.Checked F) (prices : Rounds.Prices R credit allow)
    (hs : Independent A s) (ok : R.before 0 q) (start : R.view q = initial A s) (k : ℕ) :
    let z := (E.routine F legal).run (k,dimensions A s,q)
    observeRun R z.1 = (execute A s (2*m+n) k).1 ∧
      z.2 ≤ credit q + 1 + k*(4*allow+27) := by
  have r : (machine A s).Ready (valid A s) 0 (R.view q) := start.symm ▸ initial_ready A s
  have h := R.run_spec k ok r
  have t := prices.run_bound k ok r
  rw [E.lift_run,start,rounds_eq hs] at h
  rw [E.lift_run] at t
  exact ⟨h,t⟩

theorem prefix_agreement (legal : E.Checked F) (prices : Rounds.Prices R credit allow)
    (hs : Independent A s) (ok : R.before 0 q) (start : R.view q = initial A s) (k : ℕ) :
    let z := (E.routine F legal).run (k,dimensions A s,q)
    answer s (observeRun R z.1) = GMP.Search.runUntil A s k ∧
      z.2 ≤ credit q + 1 + k*(4*allow+27) := by
  obtain ⟨e,h⟩ := measured legal prices hs ok start k
  exact ⟨congrArg (answer s) e,h⟩

/-- The unprojected output still contains the successful early-stop or
the actual frozen state. -/
theorem frozen (legal : E.Checked F) (prices : Rounds.Prices R credit allow)
    (hs : Independent A s) (ok : R.before 0 q) (start : R.view q = initial A s) (k : ℕ) :
    let z := (E.routine F legal).run (k,dimensions A s,q)
    Ensures (Pause A s (2*m+n) k) (fun t j _ _ => Pause A s (2*m+n) j t) (observeRun R z.1) ∧
      z.2 ≤ credit q + 1 + k*(4*allow+27) := by
  obtain ⟨e,h⟩ := measured legal prices hs ok start k
  exact ⟨e.symm ▸ (execute_frozen hs (Nat.le_add_right _ n) k).2,h⟩

end GMP.Search.Ordered.Input

