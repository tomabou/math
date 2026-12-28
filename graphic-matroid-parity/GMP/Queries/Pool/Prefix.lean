import GMP.Queries.Keys.Expansion

/-!
# Maintaining occupied slots as a permutation prefix

The first k images of a permutation are exactly the occupied slots.
Both directions of the permutation are kept. To insert, swap an
unoccupied slot to the next free place. To erase, swap its place
with the last occupied place.
-/

namespace GMP.Queries.Pool

open GMP.Cost GMP.Structures GMP.Structures.Rings
open Keys.Index

abbrev Table := ℕ × Rings.Data

variable {A : Type} {M k i j : ℕ} {x : Row A} {s t : Multiset (Row A)}
  {σ : Equiv.Perm ℕ}

def Occupied (σ : Equiv.Perm ℕ) (s : Multiset (Row A)) :=
  ∀ i, i ∈ s.map Prod.fst ↔ σ.symm i < s.card

theorem split (a : Legal M (x ::ₘ s)) :
    x.1 < M ∧ x.1 ∉ s.map Prod.fst ∧ Legal M s := by
  have h := a.distinct
  rw [Multiset.map_cons,Multiset.nodup_cons] at h
  exact ⟨a.good _ (Multiset.mem_cons_self _ _),h.1,a.shrink (Multiset.le_cons_self _ _)⟩

theorem Occupied.insert (a : Occupied σ s) (free : x.1 ∉ s.map Prod.fst) :
    Occupied (relink σ s.card (σ.symm x.1)) (x ::ₘ s) := by
  have h := Nat.le_of_not_gt (mt (a x.1).mpr free)
  intro i
  rw [Multiset.map_cons,Multiset.mem_cons,a,Multiset.card_cons]
  simp only [relink,Equiv.symm_trans_apply,Equiv.symm_swap]
  by_cases e : i = x.1
  · subst i; simp
  have j : σ.symm i ≠ σ.symm x.1 := fun eq => e (σ.symm.injective eq)
  by_cases f : σ.symm i = s.card
  · rw [f,Equiv.swap_apply_left]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne f j]
  omega

theorem Occupied.erase (a : Occupied σ (x ::ₘ s)) (free : x.1 ∉ s.map Prod.fst) :
    Occupied (relink σ s.card (σ.symm x.1)) s := by
  have h := (a x.1).mp (by simp)
  rw [Multiset.card_cons] at h
  intro i
  have g := a i
  rw [Multiset.map_cons,Multiset.mem_cons,Multiset.card_cons] at g
  simp only [relink,Equiv.symm_trans_apply,Equiv.symm_swap]
  by_cases e : i = x.1
  · subst i; simp [free]
  have j : σ.symm i ≠ σ.symm x.1 := fun eq => e (σ.symm.injective eq)
  rw [or_iff_right e] at g
  rw [g]
  by_cases f : σ.symm i = s.card
  · rw [f,Equiv.swap_apply_left]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne f j]
  omega

def route (p : (Bool × ℕ) × Table) : Run Table :=
  Cost.bind (Cost.read p.2.2.2 p.1.2 0) fun j =>
  Cost.bind (Cost.sub p.2.1 1) fun last =>
  Cost.bind (Cost.add p.2.1 1) fun next =>
  Cost.bind (branch (ret p.1.1)
    (fun _ => ret (p.2.1,next)) (fun _ => ret (last,last))) fun r =>
  frame Rings.splice (r.2,(r.1,j),p.2.2)

theorem route_checked : Checked Keys.Bit route := by
  certify_cost [Rings.splice_checked (F := Keys.Bit)]

theorem route_cost (z : (Bool × ℕ) × Table) : (route z).2 = 19 := by
  simp only [route,Cost.bind,branch,Cost.read,Cost.add,Cost.sub,ret,frame,Rings.splice_cost]
  cases z.1.1 <;> rfl

structure Layout (M : ℕ) (r : Table) (s : Multiset (Row A)) : Prop where
  card : r.1 = s.card
  bound : r.1 ≤ M
  order : ∃ σ, Rings.Valid r.2 M σ ∧ Occupied σ s

variable {r : Table}

theorem initial (M : ℕ) : Layout (A := A) M (0,(Rings.start M).1) 0 :=
  ⟨rfl,Nat.zero_le _,_,Rings.start_valid M,by simp [Occupied]⟩

theorem Layout.insert (l : Layout M r s) (a : Legal M (x ::ₘ s)) :
    Layout M (route ((true,x.1),r)).1 (x ::ₘ s) := by
  obtain ⟨small,free,_⟩ := split a
  obtain ⟨σ,v,h⟩ := l.order
  have room : s.card < M := Nat.lt_of_le_of_lt (Nat.le_of_not_gt (mt (h _).mpr free))
    (v.bound' small)
  change Layout M (r.1+1,(Rings.splice ((r.1,Rings.atIndex r.2.2 x.1),r.2)).1) _
  rw [l.card,v.right.2 _ small]
  exact ⟨(Multiset.card_cons _ _).symm,room,_,Rings.splice_valid v room (v.bound' small),
    h.insert free⟩

theorem Layout.erase (l : Layout M r (x ::ₘ s)) (a : Legal M (x ::ₘ s)) :
    Layout M (route ((false,x.1),r)).1 s := by
  obtain ⟨small,free,_⟩ := split a
  obtain ⟨σ,v,h⟩ := l.order
  have room := l.bound
  rw [l.card,Multiset.card_cons] at room
  change Layout M (r.1-1,(Rings.splice ((r.1-1,Rings.atIndex r.2.2 x.1),r.2)).1) _
  rw [l.card,Multiset.card_cons,Nat.add_sub_cancel,v.right.2 _ small]
  exact ⟨rfl,Nat.le_of_lt room,_,Rings.splice_valid v room (v.bound' small),h.erase free⟩

end GMP.Queries.Pool
