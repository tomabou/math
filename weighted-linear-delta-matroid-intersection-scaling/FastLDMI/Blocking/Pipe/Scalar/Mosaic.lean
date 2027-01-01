import FastLDMI.Blocking.Pipe.Scalar.RecheckTime

/-! Slab coordinates divide the global DAG into consecutive intervals. Coordinates are extended by an offset and restricted by division and remainder. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

structure Layout (n ℓ N : ℕ) : Prop where
  positive : 0 < n
  covers : n*ℓ = N

namespace Layout
variable (l : Layout n ℓ N)

def block (i : Fin N) : Fin ℓ := ⟨i.val/n,by
  rw [Nat.div_lt_iff_lt_mul l.positive,mul_comm,l.covers];exact i.isLt⟩

def index (i : Fin N) : Fin n := ⟨i.val%n,Nat.mod_lt _ l.positive⟩

def offset (j : Fin ℓ) := n*j.val

include l in
theorem end_le (j : Fin ℓ) : offset (n:=n) j + n ≤ N := by
  unfold offset
  rw [←Nat.mul_succ]
  exact le_trans (Nat.mul_le_mul_left _ j.isLt) l.covers.le

def site (j : Fin ℓ) (i : Fin n) : Fin N :=
  ⟨offset (n:=n) j+i.val,lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (l.end_le _)⟩

@[simp] theorem site_pair (i : Fin N) : l.site (l.block i) (l.index i) = i :=
  Fin.ext (Nat.div_add_mod i.val n)

@[simp] theorem block_site (j : Fin ℓ) (i : Fin n) : l.block (l.site j i) = j := by
  apply Fin.ext
  simp only [block,site,offset]
  rw [Nat.mul_add_div l.positive,Nat.div_eq_of_lt i.isLt,Nat.add_zero]

@[simp] theorem index_site (j : Fin ℓ) (i : Fin n) : l.index (l.site j i) = i := by
  have t := l.site_pair (l.site j i)
  rw [l.block_site] at t
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val t))

theorem earlier (a : i' < j') : l.block i' ≤ l.block j' :=
  Nat.div_le_div_right a.le

theorem band (i : Fin N) : bandOf n i = (l.block i).val := by
  rw [bandOf,←numericOrder_dense N i];rfl

end Layout

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
