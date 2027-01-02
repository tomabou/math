import NR15.Load.Pick

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP

open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}

open Run.Flow 
open Root.Bands (Tiles count Box)
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
namespace Batch
variable {P₀ : Type} {B : ℕ} {m₀ : Msg F} {l₀ l₁ : List (Msg F)}
  {cfg : Params} {buf : Mem (Msg F)} {fuel : P₀}
  {ρ K ε W : ℝ} {dims : ℕ × ℕ × ℕ × ℕ}


abbrev Dims := ℕ × ℕ × ℕ × ℕ
abbrev Driver (P₀ : Type) := Dims × P₀

structure Kernel (F P₀ : Type) [Field F] [DecidableEq F] where
  lhs : P₀ × ℕ × ℕ → F
  rhs : P₀ × ℕ × ℕ → F
  after : P₀ × ℕ × ℕ × F → F
  pa : Fixed F lhs
  pb : Fixed F rhs
  pc : Fixed F after

def box (d : Dims) := d.1
def rowTile (d : Dims) := d.2.1
def colTile (d : Dims) := d.2.2.1
def inner (d : Dims) := d.2.2.2

abbrev Work (P₀ : Type) := (Driver P₀ × Span) × ℕ × Mem ℕ

namespace Kernel
variable (e : Kernel F P₀)
def raw (d : Driver P₀) (j i : ℕ) :=
  e.after (d.2,i,j,dot (fun i k => e.lhs (d.2,i,k)) (fun k j => e.rhs (d.2,k,j))
    (inner d.1) i j)

def run (d : Driver P₀) (rows : Span) (j : ℕ) :=
  collect rows.2 (fun i => e.raw d j (rows.2 i)) rows.1

def loader (d : Driver P₀) (cfg : Params) (β : Bool) :=
  e.run d (side cfg.2.2.2 β)

def one (w : Work P₀) :=
  rectangle w.1.2.1 (inner w.1.1.1) fun i j => e.lhs (w.1.1.2,w.1.2.2 i,j)
def two (w : Work P₀) :=
  rectangle (inner w.1.1.1) w.2.1 fun i j => e.rhs (w.1.1.2,i,w.2.2 j)
def full (w : Work P₀) :=
  Rect.multiply (e.one w) (e.two w) w.1.2.1 (inner w.1.1.1) w.2.1

def cell (z : Work P₀ × Grid F) (j i : ℕ) :=
  e.after (z.1.1.1.2,z.1.1.2.2 i,z.1.2.2 j,z.2 i j)
def make (z : Work P₀ × Grid F) (j : ℕ) :=
  collect z.1.1.2.2 (e.cell z j) z.1.1.2.1
def all (w : Work P₀) :=
  tab (empty F) w.2.1 (e.make (w,e.full w))

theorem hit (w : Work P₀) (hj : j < w.2.1) (hi : i < w.1.2.1) :
    e.cell (w,e.full w) j i = e.raw w.1.1 (w.2.2 j) (w.1.2.2 i) := by
  simp only [cell,raw,full,Rect.multiply_in hi hj,dot]
  congr 4
  apply Finset.sum_congr rfl
  intro k _
  rw [one,two,rectangle_in _ hi k.isLt,rectangle_in _ k.isLt hj]

theorem get (w : Work P₀) (hj : j < w.2.1) :
    e.all w j = e.run w.1.1 w.1.2 (w.2.2 j) := by
  rw [all,tab_in _ _ hj]
  unfold make run
  have z (n) (h : n ≤ w.1.2.1) :
      collect w.1.2.2 (e.cell (w,e.full w) j) n =
      collect w.1.2.2 (fun i => e.raw w.1.1 (w.2.2 j) (w.1.2.2 i)) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [collect,collect,ih (by omega),e.hit _ hj h]
  exact z _ le_rfl

end Kernel

end Batch
end NR15.WP
