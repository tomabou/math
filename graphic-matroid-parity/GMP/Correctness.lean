import GMP.Graph
import GMP.Restart
import Mathlib.Data.Nat.Sqrt

/-!
# Correctness of the odd-length driver

A table may reconstruct only its *last* selection. The driver never applies
an intermediate exchange merely because its determinant was nonzero at the
start. It starts a new table after reaching the cap and performs a fresh
probe after an underfilled table. A positive probe is used only as a Boolean.

The geometric and search hypotheses of this driver are listed in `Contract`.
The charged implementation costs belong to separate theorems.
-/

namespace GMP.Driver

open UMP Finset Restart

variable {F : Type} [Field F] {n m k f : ℕ} {A : PairMatrix F n m}
variable {s t u : Selection m}

/-- Test each label once, retaining both of its positions on acceptance. -/
def greedy (accept : Selection m → Bool) : List (Fin m) → Selection m → Selection m
  | [], s => s
  | p :: ps, s => greedy accept ps (if accept (insert p s) then insert p s else s)

theorem greedy_spec {accept : Selection m → Bool}
    (ha : ∀ v, accept v = true ↔ Independent A v) (ps : List (Fin m))
    (hs : Independent A s) :
    let t := greedy accept ps s
    Independent A t ∧ s ⊆ t ∧ ∀ p ∈ ps, Independent A (insert p t) → p ∈ t := by
  induction ps generalizing s with
  | nil => exact ⟨hs, Subset.rfl, by simp⟩
  | cons p ps ih =>
    rw [greedy]
    by_cases hp : accept (insert p s) = true
    · rw [ite_eq_left hp]
      obtain ⟨ht, hle, hu⟩ := ih ((ha _).mp hp)
      refine ⟨ht, (subset_insert _ _).trans hle, ?_⟩
      intro q hq h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hle (mem_insert_self _ _)
      · exact hu _ hq h
    · rw [ite_eq_right hp]
      obtain ⟨ht, hle, hu⟩ := ih hs
      refine ⟨ht, hle, ?_⟩
      intro q hq h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hp ((ha _).mpr (Independent.subset h (insert_subset_insert _ hle)))).elim
      · exact hu _ hq h

theorem greedy_start {accept : Selection m → Bool}
    (ha : ∀ v, accept v = true ↔ Independent A v) :
    Lower A (greedy accept (List.finRange m) ∅) 3 := by
  let z := greedy accept (List.finRange m) ∅
  obtain ⟨hz, _, maximal⟩ := greedy_spec ha (List.finRange m) (independent_empty A)
  refine ⟨hz, ?_⟩
  intro t ht
  change Gain A z t at ht
  by_contra h
  change ¬3 ≤ distance z t at h
  have hd := ht.length
  have hsub : z ⊆ t :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  obtain ⟨p, hp, hnp⟩ := exists_mem_notMem_of_card_lt_card (show z.card < t.card by
    rw [ht.2]; exact Nat.lt_succ_self _)
  exact hnp (maximal p (by simp) (ht.1.subset (insert_subset hp hsub)))

def dist (k : ℕ) := 2 * k + 1

def Hit (A : PairMatrix F n m) (k : ℕ) (s : Selection m) : Prop :=
  ∃ t, Gain A s t ∧ distance s t = dist k

structure Outcome (m : ℕ) where
  chosen : Selection m
  entry : Entry

/-- `table` returns its reconstructed selection. `probe` starts a fresh
search in the original problem. `next` returns a shortest gain or failure. -/
structure Engine (m : ℕ) where
  table : ℕ → Selection m → Outcome m
  probe : ℕ → Selection m → Bool
  next : Selection m → Option (Selection m)

/-- `K` is the closure factor. A bound on future *tight* extensions is
enough. The later table is not required to use the old table internally. -/
structure TableLaw (A : PairMatrix F n m) (K cap k : ℕ)
    (s : Selection m) (out : Outcome m) : Prop where
  move : Tight A s out.chosen out.entry.wins (dist k)
  reached : out.entry.full = true → out.entry.wins = cap
  below : out.entry.full = false → out.entry.wins < cap
  residual : out.entry.full = false → ∀ j u,
    Tight A out.chosen u j (dist k) → j ≤ out.entry.wins * K

structure Contract (A : PairMatrix F n m) (K cap : ℕ → ℕ) (E : Engine m) : Prop where
  positive : ∀ k, 0 < cap k
  table : ∀ k s, Lower A s (dist k) → TableLaw A (K k) (cap k) k s (E.table k s)
  probe : ∀ k s, Lower A s (dist k) → (E.probe k s = true ↔ Hit A k s)
  next : ∀ s, Independent A s → NextSpec A s (E.next s)

variable {K cap : ℕ → ℕ} {E : Engine m}

def again (E : Engine m) (k : ℕ) (o : Outcome m) : Bool :=
  if o.entry.full then true else E.probe k o.chosen

/-- A fresh positive check after an underfilled table forces an actual
increase. This uses the residual bound for just one further gain. -/
theorem Contract.progress (h : Contract A K cap E) (hs : Lower A s (dist k))
    (ha : again E k (E.table k s) = true) : 0 < (E.table k s).entry.wins := by
  have ho := h.table k s hs
  unfold again at ha
  cases he : (E.table k s).entry.full with
  | true => rw [ho.reached he]; exact h.positive k
  | false =>
    simp only [he, Bool.false_eq_true, ite_false] at ha
    obtain ⟨v, hv, hd⟩ := (h.probe _ _ (ho.move.lower hs)).mp ha
    have hj := ho.residual he 1 v (Tight.of_gain hv hd)
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn, zero_mul] at hj
    omega

/-- The fuel is a dimension bound used only for totality of the code. -/
def layer (E : Engine m) (k : ℕ) : ℕ → Selection m → List Entry × Selection m
  | 0, s => ([], s)
  | f+1, s =>
    let o := E.table k s
    if again E k o then
      let tail := layer E k f o.chosen
      (o.entry :: tail.1, tail.2)
    else ([o.entry], o.chosen)

structure LayerLaw (A : PairMatrix F n m) (K cap : ℕ → ℕ) (k : ℕ)
    (s : Selection m) (xs : List Entry) (t : Selection m) : Prop where
  schedule : Schedule (K k) (cap k) xs
  move : Tight A s t (total xs) (dist k)
  next : Lower A t (dist (k+1))

theorem layer_spec (h : Contract A K cap E) (hs : Lower A s (dist k))
    (hf : n < 2 * (s.card + f)) :
    LayerLaw A K cap k s (layer E k f s).1 (layer E k f s).2 := by
  induction f generalizing s with
  | zero =>
    have := hs.feasible.bound
    omega
  | succ f ih =>
    have ho := h.table k s hs
    have hn := ho.move.lower hs
    have hre := fun hfull => (ho.reached hfull).ge
    simp only [layer]
    split
    · next ha =>
      have hp := h.progress hs ha
      have ht := ih hn (by have := ho.move.count; omega)
      refine ⟨.cons (fun _ => hp) hre (fun he => ho.residual he _ _ ht.move) ht.schedule,
        ?_, ht.next⟩
      exact (ho.move.append ht.move hs).2
    · next ha =>
      have he : (E.table k s).entry.full = false := by
        cases he : (E.table k s).entry.full
        · rfl
        · exact (ha (by simp [again, he])).elim
      have hnone : ¬ Hit A k (E.table k s).chosen := by
        intro hit
        apply ha
        simp only [again, he, Bool.false_eq_true, ite_false]
        exact (h.probe _ _ hn).mpr hit
      refine ⟨.cons (by simp) hre (fun _ => Nat.zero_le _) .nil, ho.move, ?_⟩
      exact hn.advance hnone

/-- Execute exactly the requested number of consecutive odd layers. -/
def walk (E : Engine m) (n : ℕ) : ℕ → ℕ → Selection m → List (List Entry) × Selection m
  | 0, _, s => ([], s)
  | f+1, k, s =>
    let z := layer E k (n/2+1) s
    let y := walk E n f (k+1) z.2
    (z.1 :: y.1, y.2)

/-- A replayable relation on the real selections at layer boundaries. -/
inductive Layers (A : PairMatrix F n m) (K cap : ℕ → ℕ) :
    ℕ → Selection m → List (List Entry) → Selection m → Prop where
  | nil {k : ℕ} {s : Selection m} (hs : Lower A s (dist k)) : Layers A K cap k s [] s
  | cons {k : ℕ} {s t u : Selection m} {x : List Entry} {xs : List (List Entry)}
      (hs : Lower A s (dist k))
      (step : LayerLaw A K cap k s x t)
      (tail : Layers A K cap (k+1) t xs u) : Layers A K cap k s (x :: xs) u

theorem walk_spec (h : Contract A K cap E) (hs : Lower A s (dist k)) (f : ℕ) :
    Layers A K cap k s (walk E n f k s).1 (walk E n f k s).2 ∧
    (walk E n f k s).1.length = f := by
  induction f generalizing k s with
  | zero => exact ⟨.nil hs, rfl⟩
  | succ f ih =>
    have hz := layer_spec h hs (f := n/2+1) (by omega)
    obtain ⟨hy, hl⟩ := ih hz.next
    exact ⟨.cons hs hz hy, congrArg Nat.succ hl⟩

variable {xs : List (List Entry)}

/-- The number of successes in a sublist of consecutive layers. -/
def wins (xs : List (List Entry)) : ℕ := (xs.map total).sum

theorem Layers.start (h : Layers A K cap k s xs t) : Lower A s (dist k) := by
  cases h with
  | nil hs | cons hs _ _ => exact hs

theorem Layers.finish (h : Layers A K cap k s xs t) :
    Lower A t (dist (k + xs.length)) := by
  induction h with
  | nil hs => exact hs
  | @cons k _ _ _ x xs _ _ _ ih =>
    rw [List.length_cons, show k + (xs.length + 1) = k + 1 + xs.length by omega]
    exact ih

theorem Layers.count (h : Layers A K cap k s xs t) : t.card = s.card + wins xs := by
  induction h with
  | nil => rfl
  | cons _ step _ ih =>
    simp only [wins, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, step.move.count, Nat.add_assoc]

/-- Summed success bounds on every suffix, hence on each dyadic interval. -/
theorem Layers.suffix_gap (h : Layers A K cap k s xs t) (j : ℕ) :
    wins (xs.drop j) * (dist (k+j) + 1) ≤ n := by
  induction h generalizing j with
  | nil => simp [wins]
  | @cons k s t u x xs hs step tail ih =>
    cases j with
    | zero =>
      have hz := Layers.cons hs step tail
      have hb := hs.gap tail.finish.feasible
      rw [hz.count, Nat.add_sub_cancel_left] at hb
      exact hb
    | succ j =>
      rw [List.drop_succ_cons, show k + j.succ = k+1+j by omega]
      exact ih j

/-- The number of odd lengths in the interval [3, sqrt n]. -/
def layerCount (n : ℕ) := (Nat.sqrt n - 1) / 2

theorem cutoff (n : ℕ) : Nat.sqrt n < dist (1 + layerCount n) := by
  unfold layerCount dist
  omega

structure Report (m : ℕ) where
  tables : List (List Entry)
  boundary : Selection m
  singles : List (Selection m)
  answer : Selection m

/-- The main loop, from a greedily maximal selection. -/
def run (E : Engine m) (n : ℕ) (s : Selection m) : Report m :=
  let z := walk E n (layerCount n) 1 s
  let y := UMP.drive E.next (n/2+1) z.2
  ⟨z.1, z.2, y.1, y.2⟩

structure Replay (A : PairMatrix F n m) (K cap : ℕ → ℕ)
    (s : Selection m) (z : Report m) : Prop where
  layers : Layers A K cap 1 s z.tables z.boundary
  number : z.tables.length = layerCount n
  terminal : UMP.Route A z.boundary z.singles z.answer

theorem run_spec (h : Contract A K cap E) (hs : Lower A s 3) :
    Replay A K cap s (run E n s) := by
  obtain ⟨hw, hn⟩ := walk_spec h (k := 1) hs (layerCount n)
  exact ⟨hw, hn, drive_route E.next h.next hw.finish.feasible (by omega)⟩

variable {z : Report m}

theorem Replay.optimal (h : Replay A K cap s z) : Optimal A z.answer :=
  h.terminal.optimal

theorem Replay.count (h : Replay A K cap s z) :
    z.answer.card = s.card + wins z.tables + z.singles.length := by
  rw [h.terminal.length, h.layers.count]

theorem Replay.single_count (h : Replay A K cap s z) :
    z.singles.length ≤ Nat.sqrt n := by
  have hg := h.layers.finish.gap h.optimal.1
  rw [h.number, h.terminal.length, Nat.add_sub_cancel_left] at hg
  by_contra hne
  have hs := Nat.lt_succ_sqrt n
  have hb := Nat.mul_le_mul (Nat.lt_of_not_ge hne) (Nat.le_succ_of_le (cutoff n))
  exact (Nat.not_lt_of_ge hg) (hs.trans_le hb)

/-- Bound on total lengths of the terminal successful searches, indexed by
remaining deficit. The last unsuccessful search is charged separately. -/
theorem Replay.single_length_sum (h : Replay A K cap s z) :
    ∑ q ∈ Finset.Icc 1 n, (UMP.lengths z.boundary z.singles q : ℝ) ≤
      n * (1 + Real.log n) :=
  h.terminal.weighted

/-- The forest statement for any engine satisfying the explicit contracts. -/
theorem maximum (G : Instance (Fin n) (Fin m)) (h : Contract G.matrix K cap E)
    (hs : Lower G.matrix s 3) : G.Maximum (run E n s).answer :=
  (G.maximum_iff_optimal _).mpr (run_spec h hs).optimal

end GMP.Driver
