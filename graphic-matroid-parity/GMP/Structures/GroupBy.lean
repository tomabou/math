import GMP.Structures.Mutations
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Multiset.Filter

/-!
# Grouping with stable insertion order

Only the mathematical description enumerates the groups. The runtime
updates one circular list and at most three outgoing adjacencies.
-/

namespace GMP.Structures.GroupBy

open GMP.Structures.Mutations

variable {A T U : Type} {B : ℕ} {f : A → ℕ} {x : A}
  {l r xs : List A}

def part (f : A → ℕ) (xs : List A) (i : ℕ) := xs.filter fun a => f a == i

def all (B : ℕ) (g : ℕ → Multiset T) :=
  ((List.range B).map g).sum

def gather (B : ℕ) (f : A → ℕ) (g : List A → Multiset T) (xs : List A) :=
  all B (fun i => g (part f xs i))

@[simp] theorem all_zero (g : ℕ → Multiset T) : all 0 g = 0 := rfl

theorem all_succ (B : ℕ) (g : ℕ → Multiset T) : all (B+1) g = all B g + g B := by
  simp [all,List.range_succ]

theorem all_empty (B : ℕ) : all B (fun _ => (0 : Multiset T)) = 0 := by
  simp [all]

theorem all_mem {a : T} {g : ℕ → Multiset T} :
    a ∈ all B g ↔ ∃ i < B, a ∈ g i := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [all_succ,Multiset.mem_add,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨B,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = B
      · subst i; exact .inr h
      · exact .inl ⟨i,by omega,h⟩

theorem all_add (g h : ℕ → Multiset T) :
    all B (fun i => g i + h i) = all B g + all B h := by
  induction B with
  | zero => simp
  | succ B ih => rw [all_succ,all_succ,all_succ,ih]; ac_rfl

theorem all_single (a : T) {k : ℕ} :
    all B (fun i => if k = i then {a} else 0) = if k < B then {a} else 0 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [all_succ,ih]
    rcases lt_trichotomy k B with h|h|h
    · simp [h,h.ne,show k < B+1 by omega]
    · simp [h]
    · simp [h.ne',show ¬k < B by omega,show ¬k < B+1 by omega]

theorem all_le {g h : ℕ → Multiset T} (e : ∀ i < B, g i ≤ h i) :
    all B g ≤ all B h := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [all_succ,all_succ]
    exact add_le_add (ih (fun i hi => e i (by omega))) (e B (by omega))

theorem all_map (u : T → U) (g : ℕ → Multiset T) :
    (all B g).map u = all B (fun i => (g i).map u) := by
  induction B with
  | zero => simp
  | succ B ih => rw [all_succ,all_succ,Multiset.map_add,ih]

theorem all_patch {g h : ℕ → Multiset T} {k : ℕ} {p : Patch T} (hk : k < B)
    (one : Effect p (g k) (h k)) (rest : ∀ i < B, i ≠ k → g i = h i) :
    Effect p (all B g) (all B h) := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [all_succ,all_succ]
    by_cases e : k = B
    · subst k
      have same : all B g = all B h := by
        apply le_antisymm <;> apply all_le <;> intro i hi <;>
          rw [rest i (by omega) (by omega)]
      obtain ⟨z,a,b⟩ := one
      rw [a,b,same]
      exact ⟨z + all B h,by ac_rfl,by ac_rfl⟩
    · obtain ⟨z,a,b⟩ := ih (by omega) (fun i hi => rest i (by omega))
      rw [a,b,rest B (by omega) (by omega)]
      exact ⟨z + h B,by ac_rfl,by ac_rfl⟩

theorem mem_part {i : ℕ} : x ∈ part f xs i ↔ x ∈ xs ∧ f x = i := by
  simp [part]

theorem all_items (good : ∀ a ∈ xs, f a < B) :
    gather B f (fun s => (s : Multiset A)) xs = (xs : Multiset A) := by
  induction xs with
  | nil => simpa [gather,part] using (all_empty (T := A) B)
  | cons a t ih =>
    have e (i : ℕ) : (part f (a::t) i : Multiset A) =
        (if f a = i then {a} else 0) + (part f t i : Multiset A) := by
      by_cases h : f a = i <;> simp [part,h]
    rw [List.forall_mem_cons] at good
    specialize ih good.2
    unfold gather at *
    simp only [e]
    rw [all_add,all_single,ite_eq_left good.1,ih]
    simp

theorem patch {g : List A → Multiset T} {p : Patch T}
    (hk : f x < B)
    (e : Effect p (g (part f l (f x) ++ x :: part f r (f x)))
        (g (part f l (f x) ++ part f r (f x)))) :
    Effect p (gather B f g (l++x::r)) (gather B f g (l++r)) := by
  apply all_patch hk
  · simpa [part,List.filter_append] using e
  intro i _ ne
  simp [part,List.filter_append,Ne.symm ne]

theorem insert {g : List A → Multiset T} {p : Patch T}
    (hk : f x < B) (e : Effect p (g (part f xs (f x))) (g (x::part f xs (f x)))) :
    Effect p (gather B f g xs) (gather B f g (x::xs)) := by
  apply all_patch hk
  · simpa [part] using e
  intro i _ ne
  simp [part,Ne.symm ne]

end GMP.Structures.GroupBy
