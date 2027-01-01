import FastLDMI.HI.Radix

/-!
# Functional matrix updates at the price of touched rows and columns

A top-level array stores a timestamp and references to one row and
one column per vertex. An entry is obtained from the more recent of
the two references. An update writes fresh rows and columns only at
marked positions. Three scans build the new top-level arrays and keep
references to the other rows and columns. Thus old versions remain
readable throughout the update.
-/
namespace FastLDMI.HI
open LDMI Finset

structure Overlay (U K : Type) where
  clock : ℕ
  stamp : U → ℕ
  row : U → U → K
  col : U → U → K

variable {U K : Type} [DecidableEq U]

def refresh (A : Mat U K) (S : Finset U) (E : Mat U K) : Mat U K :=
  fun i j => if i ∈ S ∨ j ∈ S then E i j else A i j

namespace Overlay

def start (A : Mat U K) : Overlay U K := ⟨0,fun _ => 0,A,A⟩

def read (P : Overlay U K) : Mat U K :=
  fun i j => if P.stamp j ≤ P.stamp i then P.row i j else P.col j i

def push (P : Overlay U K) (S : Finset U) (E : Mat U K) : Overlay U K where
  clock := P.clock+1
  stamp i := if i ∈ S then P.clock+1 else P.stamp i
  row i := if i ∈ S then E i else P.row i
  col i := if i ∈ S then fun j => E j i else P.col i

def Represents (P : Overlay U K) (A : Mat U K) := (∀ i, P.stamp i ≤ P.clock) ∧ P.read = A

omit [DecidableEq U] in
theorem initial (A : Mat U K) : (start A).Represents A :=
  ⟨fun _ => le_rfl,by funext i j; rfl⟩

theorem correct {P : Overlay U K} {A : Mat U K} (h : P.Represents A)
    (S : Finset U) (E : Mat U K) : (P.push S E).Represents (refresh A S E) := by
  obtain ⟨le,rfl⟩ := h
  constructor
  · intro i
    simp only [push]
    split
    · exact le_rfl
    exact (le _).trans (Nat.le_succ _)
  funext i j
  have li := le i
  have lj := le j
  by_cases x : i ∈ S <;> by_cases y : j ∈ S <;>
    simp [read,push,refresh,x,y] <;> omega

end Overlay

variable [Field K] [DecidableEq K] [Fintype U]
    {A : Mat U K} {H : Finset U} {b r c g : U}

def insRows (A : Mat U K) (H : Finset U) (b r c : U) : Finset U :=
  univ.filter fun i => i = b ∨ i = r ∨ A i i ≠ 0 ∨ (i ∈ H ∧ A c i ≠ 0)

def stripRows (A : Mat U K) (b r : U) : Finset U :=
  univ.filter fun i => i = b ∨ i = r ∨ A i r ≠ 0

theorem ins_rows (A : Mat U K) (H : Finset U) (b r c g : U) :
    refresh A (insRows A H b r c) (insertPair A H b r c g) = insertPair A H b r c g := by
  funext i j
  rw [refresh]
  split
  · rfl
  rename_i off
  simp only [insRows,mem_filter,mem_univ,true_and,not_or,not_not] at off
  obtain ⟨⟨ib,ir,ii,ih⟩,⟨jb,jr,_,jh⟩⟩ := off
  have u : inside A H c i = 0 := by
    unfold inside
    split
    · exact neg_eq_zero.mpr (not_ne_iff.mp fun n => ih ⟨‹_›,n⟩)
    rfl
  have v : inside A H c j = 0 := by
    unfold inside
    split
    · exact neg_eq_zero.mpr (not_ne_iff.mp fun n => jh ⟨‹_›,n⟩)
    rfl
  have old : beforePivot A H b r c g i j = A i j := by
    by_cases e : i = j
    · subst j; simp [beforePivot,border,ii]
    simp [beforePivot,border,e,ib,ir,jb,jr]
  have left : col (beforePivot A H b r c g) b i = 0 := by
    simp [col,basis,beforePivot,border,ib,ir,u]
  have right : col (beforePivot A H b r c g) b j = 0 := by
    simp [col,basis,beforePivot,border,jb,jr,v]
  simp [insertPair,pivot,old,left,right]

theorem strip_rows (A : Mat U K) (b r : U) :
    refresh A (stripRows A b r) (strip A b r) = strip A b r := by
  funext i j
  rw [refresh]
  split
  · rfl
  rename_i off
  simp only [stripRows,mem_filter,mem_univ,true_and,not_or,not_not] at off
  obtain ⟨⟨ib,ir,ii⟩,⟨jb,jr,jj⟩⟩ := off
  simp [strip,survives,ib,ir,jb,jr,pivot,col,basis,ii,jj]

end FastLDMI.HI
