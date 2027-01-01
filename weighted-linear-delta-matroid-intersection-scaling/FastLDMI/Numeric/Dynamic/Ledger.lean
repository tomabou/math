import FastLDMI.Numeric.Dynamic.Rules

/-!
# The pending-record ledger

A receipt is created on making a virtual leaf or appending a block of
columns. A receipt can be cashed exactly once. Receipts for distinct
ancestors may overlap. Only the simultaneous new leaves of one operation
must be pairwise disjoint. This is enough to pay for opening an arbitrary
set of old records, including the final full expansion.
-/

open Finset

namespace FastLDMI.Numeric.Dynamic.Ledger

open Dispatch

structure Receipt (I : Type) where
  vertices : Finset I
  columns : ℕ

variable {I : Type} {n M c α : ℕ} {xs ys spent fresh : List (Receipt I)}

def mass (a : Receipt I) := a.vertices.card
def slots (a : Receipt I) := 1 + a.columns
def square (a : Receipt I) := (mass a)^2
def amount (f : Receipt I → ℕ) (xs : List (Receipt I)) := (xs.map f).sum

theorem append (f : Receipt I → ℕ) (xs ys : List (Receipt I)) :
    amount f (xs++ys) = amount f xs + amount f ys := by simp [amount]

theorem cons (f : Receipt I → ℕ) (a : Receipt I) (xs : List (Receipt I)) :
    amount f (a::xs) = f a + amount f xs := rfl

theorem tables (xs : List (Receipt I)) : amount square xs ≤ (amount mass xs)^2 := by
  induction xs with
  | nil => simp [amount]
  | cons a xs ih =>
    rw [cons,cons,square,add_sq]
    omega

structure Issue (M c : ℕ) (xs : List (Receipt I)) : Prop where
  separate : xs.Pairwise (fun x y => Disjoint x.vertices y.vertices)
  large : ∀ x ∈ xs, M ≤ mass x
  few : ∀ x ∈ xs, x.columns ≤ c

theorem disjoint_size [DecidableEq I]
    (sep : xs.Pairwise (fun x y => Disjoint x.vertices y.vertices)) :
    ∃ u : Finset I, (∀ i ∈ u, ∃ x ∈ xs, i ∈ x.vertices) ∧ u.card = amount mass xs := by
  induction xs with
  | nil => exact ⟨∅,by simp,by simp [amount]⟩
  | cons a xs ih =>
    obtain ⟨s,h⟩ := List.pairwise_cons.mp sep
    obtain ⟨u,cover,sz⟩ := ih h
    have d : Disjoint a.vertices u := by
      rw [disjoint_left]
      intro i hi hj
      obtain ⟨x,hx,inside⟩ := cover i hj
      exact disjoint_left.mp (s x hx) hi inside
    refine ⟨a.vertices ∪ u,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with left|right
      · exact ⟨a,List.mem_cons_self,left⟩
      · obtain ⟨x,hx,mem⟩ := cover i right
        exact ⟨x,List.mem_cons_of_mem a hx,mem⟩
    · rw [card_union_of_disjoint d,sz,cons]
      rfl

theorem Issue.mass_le [Fintype I] (h : Issue M c xs) (size : Fintype.card I ≤ n) :
    amount mass xs ≤ n := by
  classical
  obtain ⟨u,_,eq⟩ := disjoint_size h.separate
  exact eq ▸ ((card_le_univ u).trans size)

theorem Issue.count (h : Issue M c xs) :
    M*xs.length ≤ amount mass xs ∧ amount slots xs ≤ (1+c)*xs.length := by
  induction xs with
  | nil => simp [amount]
  | cons a xs ih =>
    have t : Issue M c xs :=
      ⟨(List.pairwise_cons.mp h.separate).2,
        fun x hx => h.large x (List.mem_cons_of_mem a hx),
        fun x hx => h.few x (List.mem_cons_of_mem a hx)⟩
    obtain ⟨m,s⟩ := ih t
    have := h.large a List.mem_cons_self
    have := h.few a List.mem_cons_self
    simp only [cons,slots,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem Issue.length_le [Fintype I] (h : Issue M c xs) (size : Fintype.card I ≤ n)
    (cover : n ≤ M^2) (pos : 0 < M) : xs.length ≤ M := by
  have le := (h.count.1.trans (h.mass_le size)).trans cover
  rw [pow_two] at le
  exact Nat.le_of_mul_le_mul_left le pos

end FastLDMI.Numeric.Dynamic.Ledger
