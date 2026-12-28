import GMP.Correctness

/-!
# A deterministic implementation of the driver via any shortest-gain routine

This instance is an executable specification for testing table refinements.
It pays for a separate shortest-gain call at every successful update. Its
correctness theorem makes no time claim for that implementation.
-/

namespace GMP.Driver.Serial

open UMP Restart

variable {F : Type} [Field F] {n m k d : ℕ} {A : PairMatrix F n m}
variable {s t : Selection m}

abbrev Next (m : ℕ) := Selection m → Option (Selection m)

def Exact (A : PairMatrix F n m) (next : Next m) : Prop :=
  ∀ s, Independent A s → NextSpec A s (next s)

def choose (next : Next m) (k : ℕ) (s : Selection m) : Option (Selection m) :=
  match next s with
  | none => none
  | some t => if distance s t = dist k then some t else none

variable {next : Next m}

theorem choose_spec (h : Exact A next) (hs : Lower A s (dist k)) :
    match choose next k s with
    | none => ¬ Hit A k s
    | some t => Gain A s t ∧ distance s t = dist k := by
  have hp := h _ hs.feasible
  unfold choose
  cases he : next s with
  | none =>
    rw [he] at hp
    rintro ⟨u, hu, _⟩
    exact hp ⟨u, hu⟩
  | some t =>
    rw [he] at hp
    change Shortest A s t at hp
    dsimp only
    by_cases hd : distance s t = dist k
    · rw [ite_eq_left hd]
      exact ⟨hp.1, hd⟩
    · rw [ite_eq_right hd]
      rintro ⟨u, hu, heq⟩
      exact hd (le_antisymm ((hp.2 u hu).trans_eq heq) (hs.length t hp.1))

/-- A fresh shortest search for the test at the end of an underfilled table. -/
def probe (next : Next m) (k : ℕ) (s : Selection m) :=
  (choose next k s).isSome

theorem probe_spec (h : Exact A next) (hs : Lower A s (dist k)) :
    probe next k s = true ↔ Hit A k s := by
  have hp := choose_spec h hs
  unfold probe
  cases he : choose next k s with
  | none =>
    rw [he] at hp
    exact iff_of_false (by simp) hp
  | some t =>
    rw [he] at hp
    exact iff_of_true rfl ⟨t, hp⟩

/-- Reconstruct the whole batch by serial applications, up to a cap of d gains. -/
def fill (next : Next m) (k : ℕ) : ℕ → Selection m → Outcome m
  | 0, s => ⟨s, 0, true⟩
  | d+1, s =>
    match choose next k s with
    | none => ⟨s, 0, false⟩
    | some t =>
      let y := fill next k d t
      ⟨y.chosen, y.entry.wins + 1, y.entry.full⟩

/-- A serial table stops early only when the next odd distance is safe. -/
structure FillLaw (A : PairMatrix F n m) (k d : ℕ) (s : Selection m)
    (y : Outcome m) : Prop where
  move : Tight A s y.chosen y.entry.wins (dist k)
  reached : y.entry.full = true → y.entry.wins = d
  below : y.entry.full = false → y.entry.wins < d
  done : y.entry.full = false → Lower A y.chosen (dist (k+1))

theorem fill_spec (h : Exact A next) (hs : Lower A s (dist k)) (d : ℕ) :
    FillLaw A k d s (fill next k d s) := by
  induction d generalizing s with
  | zero => exact ⟨Tight.refl hs.feasible _, fun _ => rfl, by simp [fill], by simp [fill]⟩
  | succ d ih =>
    have hp := choose_spec h hs
    rw [fill]
    cases he : choose next k s with
    | none =>
      rw [he] at hp
      change ¬Hit A k s at hp
      exact ⟨Tight.refl hs.feasible _, by simp, fun _ => Nat.zero_lt_succ _, fun _ =>
        hs.advance hp⟩
    | some t =>
      rw [he] at hp
      change Gain A s t ∧ distance s t = dist k at hp
      have hg := Tight.of_gain hp.1 hp.2
      have ht := ih (hg.lower hs)
      refine ⟨?_, fun heq => congrArg Nat.succ (ht.reached heq),
        fun heq => Nat.succ_lt_succ (ht.below heq), ht.done⟩
      simpa only [Nat.add_comm 1] using (hg.append ht.move hs).2

theorem FillLaw.table {y : Outcome m} (h : FillLaw A k d s y) (K : ℕ) :
    TableLaw A K d k s y := by
  refine ⟨h.move, h.reached, h.below, ?_⟩
  intro he j u hu
  have hb := (h.done he).comparison hu.feasible
  rw [hu.count, Nat.add_sub_cancel_left, hu.dist,
    show dist (k+1) = dist k + 2 by unfold dist; omega, Nat.mul_add, Nat.mul_two] at hb
  omega

/-- Plug an ordinary shortest-gain solver into the table interface. -/
def engine (next : Next m) (cap : ℕ → ℕ) : Engine m :=
  ⟨fun k => fill next k (cap k), probe next, next⟩

theorem contract (h : Exact A next) (K cap : ℕ → ℕ) (hc : ∀ k, 0 < cap k) :
    Contract A K cap (engine next cap) :=
  ⟨hc, fun _ _ hs => (fill_spec h hs _).table _, fun _ _ hs => probe_spec h hs, h⟩

/-- A finite, deterministic test for a reference implementation. -/
def test [Fintype F] [DecidableEq F] (A : PairMatrix F n m) (s : Selection m) : Bool :=
  @decide (Independent A s) (UMP.Reference.decideIndependent A s)

theorem test_iff [Fintype F] [DecidableEq F] (A : PairMatrix F n m) (s : Selection m) :
    test A s = true ↔ Independent A s := by
  unfold test
  let := UMP.Reference.decideIndependent A s
  exact decide_eq_true_iff

/-- The output includes table counts and all terminal selections. -/
def execute (G : Instance (Fin n) (Fin m)) (next : Next m) (cap : ℕ → ℕ) :=
  run (engine next cap) n (greedy (test G.matrix) (List.finRange m) ∅)

theorem execute_replay (G : Instance (Fin n) (Fin m)) (h : Exact G.matrix next)
    (K cap : ℕ → ℕ) (hc : ∀ k, 0 < cap k) :
    Replay G.matrix K cap (greedy (test G.matrix) (List.finRange m) ∅)
      (execute G next cap) :=
  run_spec (contract h K cap hc) (greedy_start (test_iff G.matrix))

theorem execute_maximum (G : Instance (Fin n) (Fin m)) (h : Exact G.matrix next)
    (cap : ℕ → ℕ) (hc : ∀ k, 0 < cap k) :
    G.Maximum (execute G next cap).answer :=
  (G.maximum_iff_optimal _).mpr (execute_replay G h (fun _ => 1) cap hc).optimal

/-- The reference routine enumerates the power set. It is for small test cases. -/
def reference (G : Instance (Fin n) (Fin m)) (cap : ℕ → ℕ) :=
  execute G (UMP.Reference.next G.matrix) cap

theorem reference_maximum (G : Instance (Fin n) (Fin m))
    (cap : ℕ → ℕ) (hc : ∀ k, 0 < cap k) : G.Maximum (reference G cap).answer :=
  execute_maximum G (fun s _ => UMP.Reference.next_spec G.matrix s) cap hc

end GMP.Driver.Serial
