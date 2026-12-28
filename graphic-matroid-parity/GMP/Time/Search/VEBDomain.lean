import GMP.Time.Search.VEBSlot

/-!
# The set represented by each extremum pair and its substructures
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

def cut (S : Set ℕ) (v : ℕ) := {x | x ∈ S ∧ v < x+1}

def bucket (b : ℕ) (S : Set ℕ) (i : ℕ) := {j | j < b ∧ b*i + j ∈ S}

def summary (b : ℕ) (S : Set ℕ) := {i | (bucket b S i).Nonempty}

structure Head (a : ℕ → ℕ) (p u : ℕ) (S : Set ℕ) : Prop where
  range : ∀ x ∈ S, x < u
  low : a p ≠ 0 → a p-1 ∈ S
  high : a (p+1) ≠ 0 → a (p+1)-1 ∈ S
  encloses : ∀ x ∈ S, 0 < a p ∧ a p ≤ x+1 ∧ x+1 ≤ a (p+1)

def Tree (a : ℕ → ℕ) (p : ℕ) : ℕ → Set ℕ → Prop
  | 0, S => Head a p 2 S
  | h+1, S =>
    let b := radix h
    let t := cut S (a p)
    Head a p (b*b) S ∧
    Tree a (sector p b 0) h (summary b t) ∧
    ∀ i < b, Tree a (sector p b (i+1)) h (bucket b t i)

variable {p h x u : ℕ} {a c : ℕ → ℕ} {S : Set ℕ}

theorem Head.none (v : Head a p u S) (z : a p = 0) : S = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun x sx => (v.encloses x sx).1.ne' z

theorem Head.empty (v : Head a p u ∅) : a p = 0 ∧ a (p+1) = 0 := by
  exact ⟨by_contra fun n => v.low n,by_contra fun n => v.high n⟩

theorem Head.transport (v : Head a p u S) (l : a p = c p) (r : a (p+1) = c (p+1)) :
    Head c p u S := by
  constructor
  · exact v.range
  · rw [← l]; exact v.low
  · rw [← r]; exact v.high
  rw [← l,← r]
  exact v.encloses

theorem Tree.head (v : Tree a p h S) : Head a p (radix h) S := by
  cases h with
  | zero => exact v
  | succ h => rw [Tree] at v; exact v.1

theorem Tree.low (v : Tree a p h S) (s : S.Nonempty) : 0 < a p :=
  by obtain ⟨x,sx⟩ := s; exact (v.head.encloses x sx).1

theorem Tree.transport (v : Tree a p h S) (eq : EqualOn a c p h) : Tree c p h S := by
  have bound := room h
  have lo := eq p (by unfold Within; omega)
  have hi := eq (p+1) (by unfold Within; omega)
  induction h generalizing p S with
  | zero => exact v.head.transport lo hi
  | succ h ih =>
    rw [Tree] at v ⊢
    rw [← lo]
    rcases v with ⟨top,sum,sub⟩
    have pass {i : ℕ} (hi : i ≤ radix h) : EqualOn a c (sector p (radix h) i) h :=
      fun x hx => eq x (hx.parent hi)
    have atSub {i S} (hi : i ≤ radix h) (t : Tree a (sector p (radix h) i) h S) :
        Tree c (sector p (radix h) i) h S := by
      have room := VEB.room h
      exact ih t (pass hi) room (pass hi _ (by unfold Within; omega))
        (pass hi _ (by unfold Within; omega))
    exact ⟨top.transport lo hi,atSub (Nat.zero_le _) sum,fun i h => atSub h (sub i h)⟩

@[simp] theorem cut_empty (v : ℕ) : cut ∅ v = ∅ := by ext; simp [cut]

@[simp] theorem bucket_empty (b i : ℕ) : bucket b ∅ i = ∅ := by ext; simp [bucket]

@[simp] theorem summary_empty (b : ℕ) : summary b ∅ = ∅ := by ext; simp [summary]

theorem Tree.blank (z : ∀ x, Within p h x → a x = 0) : Tree a p h ∅ := by
  induction h generalizing p with
  | zero =>
    have b := room 0
    have l := z p (by unfold Within; omega)
    have r := z (p+1) (by unfold Within; omega)
    rw [Tree]
    constructor <;> simp [l,r]
  | succ h ih =>
    have b := room (h+1)
    have l := z p (by unfold Within; omega)
    have r := z (p+1) (by unfold Within; omega)
    rw [Tree]
    simp only [cut_empty,summary_empty,bucket_empty]
    refine ⟨?_,ih (fun i v => z i (v.parent (Nat.zero_le _))),fun i hi =>
      ih (fun x v => z x (v.parent hi))⟩
    constructor <;> simp [l,r]

end GMP.Search.VEB

