import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Nodup

/-!
# A list of Euler ranks supporting permanent interval deletions

At the beginning of each deleted block the list retains one
inactive index. The next deletion can cross the entire block by
one pointer. The number of retained indices pays for the scans.
-/

namespace GMP.Panels.Cuts

open Finset

abbrev Links := Array ℕ

def read (a : Links) (i : ℕ) := a[i]?.getD 0
def Live (a : Links) (i : ℕ) := read a i = 0

instance (a : Links) (i : ℕ) : Decidable (Live a i) := by unfold Live; infer_instance

def jump (a : Links) (i : ℕ) := if Live a i then i+1 else read a i

structure Next (U : Finset ℕ) (i j : ℕ) : Prop where
  after : i < j
  mem : j ∈ U
  least : ∀ x ∈ U, i < x → j ≤ x

structure Sorted (a : Links) (U : Finset ℕ) : Prop where
  short : ∀ i ∈ U, i ≤ a.size
  endMem : a.size ∈ U
  live : ∀ i, i < a.size → Live a i → i ∈ U
  next : ∀ i ∈ U, i < a.size → Next U i (jump a i)

inductive Segment (a : Links) (e : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | done {i : ℕ} (h : e ≤ i) : Segment a e i [] i
  | next {i k : ℕ} {xs : List ℕ} (h : i < e) (tail : Segment a e (jump a i) xs k) :
    Segment a e i (i::xs) k

variable {a : Links} {U : Finset ℕ} {e i j k L : ℕ} {xs : List ℕ}

theorem initial (L : ℕ) : Sorted (Array.replicate L 0) (range (L+1)) := by
  refine ⟨by simp [Nat.lt_succ_iff],by simp,?_,?_⟩
  · intro i h _; simp at h ⊢; omega
  · intro i _ h
    simp only [Array.size_replicate] at h
    rw [jump,ite_eq_left (by simp [Live,read,h])]
    exact ⟨by omega,by simp [h],fun _ _ lt => lt⟩

theorem Sorted.segment (ok : Sorted a U) (start : i ∈ U) (valid : e ≤ a.size) :
    ∃ xs k, Segment a e i xs k := by
  suffices ∀ l, ∀ j ∈ U, e ≤ j+l → ∃ xs k, Segment a e j xs k from
    this e i start (by omega)
  intro l
  induction l with
  | zero => exact fun j _ h => ⟨[],j,.done h⟩
  | succ l ih =>
    intro j m lim
    by_cases yes : e ≤ j
    · exact ⟨[],j,.done yes⟩
    have t := ok.next _ m (by omega)
    obtain ⟨ys,k,f⟩ := ih _ t.mem (by have := t.after; omega)
    exact ⟨j::ys,k,.next (by omega) f⟩

structure Complete (a : Links) (U : Finset ℕ) (i e : ℕ) (xs : List ℕ) (k : ℕ) : Prop where
  endMem : k ∈ U
  stop : e ≤ k
  first : ∀ x ∈ U, i ≤ x → e ≤ x → k ≤ x
  entries : ∀ x, x ∈ xs ↔ x ∈ U ∧ i ≤ x ∧ x < e
  nodup : xs.Nodup
  length : i+xs.length ≤ k

theorem Segment.complete (p : Segment a e i xs k) (ok : Sorted a U)
    (start : i ∈ U) (valid : e ≤ a.size) : Complete a U i e xs k := by
  induction p with
  | @done i h =>
    exact ⟨start,h,fun _ _ le _ => le,fun _ => by simp; omega,by simp,le_rfl⟩
  | @next i k xs h _ ih =>
    have t := ok.next _ start (h.trans_le valid)
    have a := ih t.mem
    refine ⟨a.endMem,a.stop,?_,?_,?_,?_⟩
    · intro x m _ hi
      exact a.first x m (t.least _ m (by omega)) hi
    · intro x
      rw [List.mem_cons,a.entries]
      constructor
      · rintro (rfl|⟨m,lo,hi⟩)
        · exact ⟨start,le_rfl,h⟩
        · exact ⟨m,t.after.le.trans lo,hi⟩
      · rintro ⟨m,lo,hi⟩
        rcases lo.eq_or_lt with rfl|lt
        · exact .inl rfl
        · exact .inr ⟨m,t.least _ m lt,hi⟩
    · exact List.nodup_cons.mpr ⟨fun m => (not_le_of_gt t.after) ((a.entries i).mp m).2.1,a.nodup⟩
    · have := a.length
      have := t.after
      rw [List.length_cons]
      omega

end GMP.Panels.Cuts
