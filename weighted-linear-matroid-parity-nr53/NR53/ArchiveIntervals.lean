import NR53.ArchiveRhythm
import NR53.ArchivePrior

/-! Recover every saved length and its prefix sum by differences of successive timestamps, including an initially empty branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable {d : Deltas F} {q : Times} {g : Pile F} {z : Mem (Data F)} {a : F}

/-! A frame is represented by seven scalar fields including an index of a frozen data handle. The shared times and individual deltas determine all fields. -/
abbrev Summary (F : Type) := ℕ × ℕ × F
abbrev Foot (F : Type) := ℕ × Summary F
abbrev Slot (F : Type) := ℕ × ℕ × F × ℕ × Summary F

def foot (g : Pile F) : Foot F := (g.1,Pile.prefixAt g g.2.1)

def increase (u : Summary F) (i j t : ℕ) (a : F) : Summary F :=
  (u.1+t,u.2.1+(if i = j then t else 0),u.2.2+a)

def record (w : Foot F) (i j : ℕ) (q : Times) (d : Deltas F) (k : ℕ) : Slot F :=
  let p := pairAt d k
  (saved w.1 q k,j,p.1,(q.2 k).2,increase w.2 i j (added w.1 q k) p.2)

def load (z : Mem (Data F)) (x : Slot F) : FrameAt F :=
  (x.1,x.2.1,x.2.2.1,z x.2.2.2.1,x.2.2.2.2)

theorem increase_add (u : Summary F) (i j k l : ℕ) (a b : F) :
    increase (increase u i j k a) i j l b = increase u i j (k+l) (a+b) := by
  by_cases e : i = j <;> simp [increase,e,add_assoc]

end NR53.Front.Archive
