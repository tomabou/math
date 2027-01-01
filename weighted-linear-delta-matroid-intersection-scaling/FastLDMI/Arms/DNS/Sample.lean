import FastLDMI.Arms.DNS.Witness
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Enumerating a prescribed number of distinct witnesses -/

structure Sample (s : Finset V) (b : ℕ) (l : List V) : Prop where
  nodup : l.Nodup
  sub : ∀ x ∈ l, x ∈ s
  short : l.length ≤ b
  full : l.length < b → ∀ x ∈ s, x ∈ l

namespace Sample
variable {l r : List V}

omit [DecidableEq V] in
theorem zero (s : Finset V) : Sample s 0 [] := ⟨.nil,by simp,le_rfl,by simp⟩

omit [DecidableEq V] in
theorem nil (n : ℕ) : Sample (∅ : Finset V) n [] :=
  ⟨.nil,by simp,Nat.zero_le _,by simp⟩

omit [DecidableEq V] in
theorem singleton (x : V) (p : 0 < n) : Sample {x} n [x] :=
  ⟨by simp,by simp,p,by simp⟩

theorem subset (h : Sample s n l) : l.toFinset ⊆ s :=
  fun x p => h.sub x (List.mem_toFinset.mp p)

theorem exact_of_lt (h : Sample s n l) (p : l.length < n) : l.toFinset = s :=
  Subset.antisymm h.subset (fun x q => List.mem_toFinset.mpr (h.full p x q))

theorem bound (h : Sample s n l) : l.length ≤ s.card := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  exact card_le_card h.subset

theorem length (h : Sample s n l) : l.length = min n s.card := by
  have p := h.short
  have q := h.bound
  by_cases e : l.length < n
  · have k := List.toFinset_card_of_nodup h.nodup
    rw [h.exact_of_lt e] at k
    omega
  omega

theorem append (d : Disjoint s t) (h : Sample s n l)
    (g : Sample t (n-l.length) r) : Sample (s ∪ t) n (l ++ r) := by
  have q := h.short
  have p := g.short
  constructor
  · rw [List.nodup_append]
    refine ⟨h.nodup,g.nodup,?_⟩
    intro x a y b e
    subst y
    exact disjoint_left.mp d (h.sub x a) (g.sub x b)
  · intro x a
    rw [List.mem_append] at a
    exact mem_union.mpr (a.imp (h.sub x) (g.sub x))
  · rw [List.length_append];omega
  intro e x u
  rw [List.length_append] at e
  exact List.mem_append.mpr ((mem_union.mp u).imp
    (h.full (by omega) x) (g.full (by omega) x))

end Sample

variable [DecidableEq K] {c : K}

def diff (B : Matrix V V K) (s : Finset V) (i j : V) (c : K) :=
  s.filter (fun x => B i x ≠ c * B j x)

omit [DecidableEq V] in
theorem diff_empty : diff B s i j c = ∅ ↔ Identical B s i j c := by
  simp [diff,filter_eq_empty_iff,Identical]

theorem diff_union (B : Matrix V V K) (s t : Finset V) (i j : V) (c : K) :
    diff B (s ∪ t) i j c = diff B s i j c ∪ diff B t i j c := by
  exact filter_union _ _ _

omit [DecidableEq V] in
theorem diff_apart (B : Matrix V V K) (d : Disjoint s t) (i j : V) (c : K) :
    Disjoint (diff B s i j c) (diff B t i j c) :=
  d.mono (filter_subset _ _) (filter_subset _ _)

theorem exact_or_filled {l : List V} (q : Sample (diff B s i j c) n l)
    (p : 0 < n) (h : l.length = 0) : Identical B s i j c := by
  rw [← diff_empty,← q.exact_of_lt (by omega),List.length_eq_zero_iff.mp h]
  rfl

end FastLDMI.Arms.DNS
