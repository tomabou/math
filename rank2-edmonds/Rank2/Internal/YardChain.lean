import Rank2.Family.Grouping

/-! Disjoint component buckets at the beginning of a pass.
Index zero means empty. A pointer to vertex i has value i+1.
A link can be written once, when processing that vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round.Yard
open Internal Large Large.Flow
variable {m d k h : ℕ} {i j : Fin m} {K : Type} [Field K] [DecidableEq K]
  {C : Route m} {H : Flat m K} {g : Gauge K} {L : List (Fin m)}

inductive Chain (f : Fin m → ℕ) : ℕ → Area m → Prop
  | empty : Chain f 0 ∅
  | cons (i : Fin m) {S : Area m} (hi : i ∉ S) (h : Chain f (f i) S) :
      Chain f (i.val+1) (insert i S)

namespace Chain

theorem change {f : Fin m → ℕ} {n : ℕ} {S : Area m} (hc : Chain f n S)
    (hi : i ∉ S) (t : ℕ) : Chain (Function.update f i t) n S := by
  induction hc with
  | empty => exact .empty
  | @cons j T hj h ih =>
    have hij : j ≠ i := fun e => hi (e ▸ Finset.mem_insert_self _ _)
    apply Chain.cons j hj
    rw [Function.update_of_ne hij]
    exact ih fun hm => hi (Finset.mem_insert_of_mem hm)

theorem active {f : Fin m → ℕ} {n : ℕ} {S : Area m} (hc : Chain f n S) :
    1 ≤ n ↔ S.Nonempty := by
  cases hc with
  | empty => simp
  | cons i _ _ => simp

end Chain

structure Buckets (m : ℕ) where
  first : Fin m → ℕ
  next : Fin m → ℕ
  start : Fin m → Area m

def empty (m : ℕ) : Buckets m := ⟨fun _ => 0,fun _ => 0,fun _ => ∅⟩

def add (u : Buckets m) (i j : Fin m) : Buckets m :=
  ⟨Function.update u.first j (i.val+1),Function.update u.next i (u.first j),
    Function.update u.start j (insert i (u.start j))⟩

structure Ready (C : Route m) (L : List (Fin m)) (u : Buckets m) : Prop where
  linked : ∀ j, Chain u.next (u.first j) (u.start j)
  mem : ∀ i j, i ∈ u.start j ↔ i ∈ L ∧ i ∈ C.zone j

variable {u : Buckets m}

theorem empty_ok (C : Route m) : Ready C [] (empty m) :=
  ⟨fun _ => .empty,fun _ _ => by simp [empty]⟩

theorem Ready.fresh (hu : Ready C L u) (hi : i ∉ L) (j : Fin m) : i ∉ u.start j :=
  fun h => hi ((hu.mem i j).mp h).1

theorem Ready.add (hu : Ready C L u) (hi : i ∉ L) (hs : C.Split) (hj : i ∈ C.zone j) :
    Ready C (i::L) (Yard.add u i j) := by
  constructor
  · intro t
    have he := (hu.linked t).change (hu.fresh hi t) (u.first j)
    by_cases ht : t = j
    · subst t
      simp only [Yard.add,Function.update_self]
      apply Chain.cons i (hu.fresh hi j)
      rwa [Function.update_self]
    simpa [Yard.add,ht] using he
  · intro v t
    by_cases ht : t = j
    · subst t
      simp only [Yard.add,Function.update_self,Finset.mem_insert,hu.mem,List.mem_cons]
      by_cases h : v = i
      · simp [h,hj]
      simp [h]
    have hh : i ∉ C.zone t := fun h => ht (hs h hj)
    by_cases h : v = i
    · simp [h,Yard.add,ht,hu.mem,hh]
    simp [Yard.add,ht,hu.mem,h]

end Rank2.Local.Round.Yard
