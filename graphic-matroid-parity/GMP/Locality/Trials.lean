import GMP.Locality.Endpoint
import GMP.Ownership.Stops

/-!
# Every completed trial in a sequence

This optional strengthening includes all the proposed masks that
are dropped on failure. The program state may change between trials.
All trial results and the full prefix of the scalar trace remain
unchanged under simultaneous edits outside the chosen positions.
-/

namespace GMP.Execution.Locality.Trials

open Ownership

abbrev Check := Shortcut.Check

def shape (q : Check) : Prop :=
  Typed q (.pair .index (.table .index))
    (.pair (.pair (.pair .index (.table .index)) (.table .bit)) .bit)

private def bits : Visible Screen.K
  | _, .bit => True
  | _, _ => False

private theorem exposed {u v : Array Bool} {s : Finset ℕ}
    (h : Agree bits s (.table .bit) u v) : u = v := by
  refine Array.ext h.size ?_
  intro i p q
  exact h.2 _ (.inr trivial) p q

abbrev Data := Array Bool × Bool

def proposed (r : Screen.Answer × Bool) : Data := (r.1.2,r.2)

def record (r : Log (Screen.Answer × Bool)) (more : GMP.Input → Log (List Data)) :
    Log (List Data) :=
  let y := if r.1.2 then pureVal [] else more r.1.1.1
  (proposed r.1 :: y.1,r.2 ++ .assign :: .guard :: y.2)

def history : List Check → GMP.Input → Log (List Data)
  | [],_ => pureVal []
  | q :: fs,x => record (q.eval x) (history fs)

private theorem one {q : GMP.Input → Log (Screen.Answer × Bool)}
    {more : GMP.Input → Log (List Data)}
    (h : Supported bits (.pair .index (.table .index))
      (.pair (.pair (.pair .index (.table .index)) (.table .bit)) .bit) q)
    (tail : Observed bits (.pair .index (.table .index)) more) :
    Observed bits (.pair .index (.table .index)) (fun x => record (q x) more) := by
  intro x
  obtain ⟨s,small,obs⟩ := h x
  by_cases hit : (q x).1.2 = true
  · refine ⟨s,?_,?_⟩
    · simpa [record,hit,pureVal] using small
    intro t larger y matchAt
    obtain ⟨out,events⟩ := obs t larger y matchAt
    have flag : (q x).1.2 = (q y).1.2 := out.right
    have mask := exposed out.left.right
    simp only [record,proposed,← events,← mask,← flag,hit,↓reduceIte]
  obtain ⟨r,paid,ok⟩ := tail (q x).1.1.1
  refine ⟨s ∪ r,?_,?_⟩
  · have hcost := (Finset.card_union_le s r).trans (Nat.add_le_add small paid)
    simpa [record,hit] using hcost
  intro t larger y matchAt
  obtain ⟨out,events⟩ := obs t (Finset.union_subset_iff.mp larger).1 y matchAt
  have flag : (q x).1.2 = (q y).1.2 := out.right
  have mask := exposed out.left.right
  have rest := ok t (Finset.union_subset_iff.mp larger).2 (q y).1.1.1 out.left.left
  simp only [record,proposed,← events,← mask,← flag,hit,rest]

private theorem seen {fs : List Check} (legal : ∀ q ∈ fs, shape q) :
    Observed bits (.pair .index (.table .index)) (history fs) := by
  induction fs with
  | nil =>
    intro x
    exact ⟨∅,Nat.zero_le _,fun _ _ _ _ => rfl⟩
  | cons q fs ih =>
    exact one (program bits (legal q (List.mem_cons_self ..)))
      (ih (fun p hp => legal p (List.mem_cons_of_mem _ hp)))

theorem supported {fs : List Check} (legal : ∀ q ∈ fs, shape q) (n : ℕ) (a : Array ℕ) :
    ∃ s : Finset ℕ, s.card ≤ (history fs (n,a)).2.count .load ∧
      (∀ i ∈ s, i < a.size) ∧
      ∀ b : Array ℕ, a.size = b.size → (∀ i ∈ s, a[i]? = b[i]?) →
        history fs (n,a) = history fs (n,b) := by
  obtain ⟨v,small,ok⟩ := seen legal (n,a)
  refine ⟨v.filter (· < a.size),(Finset.card_filter_le _ _).trans small,
    fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  intro b size same
  refine ok v (fun _ h => h) (n,b) ⟨rfl,rows (fun h => h) size ?_⟩
  intro i hi
  by_cases e : i < a.size
  · exact same i (Finset.mem_filter.mpr ⟨hi,e⟩)
  have ha := Nat.le_of_not_lt e
  rw [Array.getElem?_eq_none ha,Array.getElem?_eq_none (size.symm.trans_le ha)]

theorem trace (fs : List Check) (x : GMP.Input) :
    (history fs x).2 = (Shortcut.probe fs x).2 := by
  induction fs generalizing x with
  | nil => rfl
  | cons q fs ih =>
    by_cases hit : (q.eval x).1.2 = true <;>
      simp [history,record,Shortcut.probe,hit,pureVal,ih]

end GMP.Execution.Locality.Trials
