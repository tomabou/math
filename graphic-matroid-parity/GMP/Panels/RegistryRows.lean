import GMP.Panels.SeedProof
import GMP.Panels.Balance
import GMP.Structures.Credit
import GMP.Queries.Keys.Expansion

/-!
# Active rows at the numerical registration interface

Internal color names can change by a permutation. A callback receives
only active rows with their current physical color, using the global
slot as the address.
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations GMP.Queries.Keys Colors Finset

abbrev Row := Index.Row ℕ
abbrev Legal (n : ℕ) := Index.Legal (X := ℕ) n
abbrev Listener (S : Type) := Handler Row S
abbrev Model (S : Type) := Account Row S

variable {n : ℕ} {u v : Front (Fin n)} {i j d : Fin n}

def keys (u : Front (Fin n)) := univ.filter fun i => u.keep i = true

def row (u : Front (Fin n)) (i : Fin n) : Row := (i.val,(u.tint i).val)

def rows (u : Front (Fin n)) : Multiset Row := (keys u).val.map (row u)

theorem member : i ∈ keys u ↔ u.keep i = true := by simp [keys]

theorem legal (u : Front (Fin n)) : Legal n (rows u) := by
  constructor
  · rw [rows,Multiset.map_map]
    exact (keys u).nodup.map Fin.val_injective
  intro x h
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
  exact i.isLt

theorem rows_mem {x : Row} : x ∈ rows u ↔ ∃ i, u.keep i = true ∧ row u i = x := by
  simp [rows,keys]

theorem rows_ext (keep : v.keep = u.keep)
    (same : ∀ i, u.keep i = true → v.tint i = u.tint i) : rows v = rows u := by
  have e : keys v = keys u := by rw [keys,keys,keep]
  rw [rows,rows,e]
  exact Multiset.map_congr rfl fun i hi => by rw [row,row,same _ (member.mp hi)]

theorem keys_erase (u : Front (Fin n)) (i : Fin n) :
    keys (u.erase i) = (keys u).erase i := by
  ext j
  rw [Finset.mem_erase,member,member,Front.erase]
  by_cases e : j = i <;> simp [e]

theorem rows_erase (hi : u.keep i = true) :
    rows u = row u i ::ₘ rows (u.erase i) := by
  have e : i ∈ keys u := member.mpr hi
  have same : row (u.erase i) = row u := rfl
  rw [rows,rows,keys_erase,same,← Multiset.map_cons]
  exact congrArg (Multiset.map (row u)) (Multiset.cons_erase (s := (keys u).val) e).symm

def paint (u : Front (Fin n)) (d : Fin n) (xs : List (Fin n)) : Front (Fin n) :=
  ⟨u.keep,fun i => if i ∈ xs then d else u.tint i⟩

theorem paint_nil (u : Front (Fin n)) (d : Fin n) : paint u d [] = u := by
  simp [paint]

theorem paint_cons (u : Front (Fin n)) (d i : Fin n) (xs : List (Fin n)) :
    paint (paint u d [i]) d xs = paint u d (i::xs) := by
  unfold paint
  congr
  funext j
  by_cases e : j = i <;> simp [e]

theorem paint_active (d : Fin n) (hi : u.keep i = true) :
    rows (paint u d [i]) = (i.val,d.val) ::ₘ rows (u.erase i) := by
  rw [rows_erase (i := i) (u := paint u d [i]) hi]
  have r : row (paint u d [i]) i = (i.val,d.val) := by simp [row,paint]
  rw [r]
  congr 1
  refine rows_ext ?_ ?_
  · rfl
  intro j hj
  by_cases e : j = i
  · simp [Front.erase,e] at hj
  · simp [Front.erase,paint,e]

theorem paint_dead (d : Fin n) (hi : u.keep i = false) :
    rows (paint u d [i]) = rows u := by
  refine rows_ext ?_ ?_
  · rfl
  intro j hj
  have ne : j ≠ i := by intro h; subst j; simp [hi] at hj
  simp [paint,ne]

end GMP.Panels.Registry
