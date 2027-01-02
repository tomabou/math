import NR53.PivotColor
import NR53.ScanIds
import NR53.UpdateCode

/-! A sparse table of full rows indexed by original coordinates. A cell and its reflected entry are obtained with a constant number of primitive instructions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flip
open Finset Matrix Module Skew Wedge Wedge.Spin Elim
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {side : Fin n → Bool} {X : List (Fin n)}
  {i j : Fin n}

abbrev Board (F : Type) := ℕ × Mem Bool × Grid F
abbrev Request (F : Type) := Board F × Mem Bool
abbrev Packet (F : Type) := Request F × Ids × Mem Bool × Ids

def cell (x : Board F) (i j : ℕ) :=
  if x.2.1 i then x.2.2 i j else if x.2.1 j then 0-x.2.2 j i else 0

structure Encodes (x : Board F) (A : Matrix (Fin n) (Fin n) F)
    (side : Fin n → Bool) : Prop where
  size : x.1 = n
  color : ∀ i : Fin n, x.2.1 i.val = side i
  row : ∀ i j : Fin n, side i = true → x.2.2 i.val j.val = A i j
  alt : Alt A
  graded : Graded A side Bool.not

theorem Encodes.read {x : Board F} (a : Encodes x A side) (i j : Fin n) :
    cell x i.val j.val = A i j := by
  rw [cell,a.color i,a.color j]
  split
  next q => exact a.row i j q
  next u =>
    split
    next q => rw [a.row _ _ q,zero_sub,← a.alt.entry]
    next v =>
      symm
      by_contra e
      have h := a.graded _ _ e
      simp [Bool.eq_false_iff.mpr u,Bool.eq_false_iff.mpr v] at h

def changed (x : Request F) :=
  tab false x.1.1 (fun i => if x.2 i then !(x.1.2.1 i) else x.1.2.1 i)

def build (x : Request F) : Packet F :=
  (x,enumerate x.2 x.1.1,changed x,enumerate (changed x) x.1.1)

def height (y : Packet F) := max y.2.1.1 y.2.2.2.1

structure Correct (x : Request F) (A : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool)
    (X : List (Fin n)) : Prop where
  src : Encodes x.1 A side
  mask : ∀ i : Fin n, x.2 i.val = true ↔ i ∈ X
  nodup : X.Nodup
  legal : Regular (corner A X)

structure Plan (y : Packet F) (A : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool)
    (X : List (Fin n)) : Prop where
  ok : Correct y.1 A side X
  chosen : Lists y.1.2 n y.2.1
  bits : ∀ i : Fin n, y.2.2.1 i.val = switched side X i
  rows : Lists y.2.2.1 n y.2.2.2

theorem planned {x : Request F} (a : Correct x A side X) : Plan (build x) A side X := by
  refine ⟨a,by simp only [build,a.src.size];exact enumerate_spec _ _,?_,?_⟩
  · intro i
    change changed x i.val = _
    rw [changed,a.src.size,tab_in _ _ i.isLt,a.src.color]
    simp [a.mask,switched]
  · change Lists (changed x) n (enumerate (changed x) x.1.1)
    rw [a.src.size];exact enumerate_spec _ _

end NR53.Flip
