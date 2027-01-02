import NR53.ExploreComplete
import NR53.ReelFind
import NR53.ReelClip
import UMP.ShellTreeTransferBatch

/-! Column lists and their scalar matrix entries. The cost parameter of a probe uses just the first column. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev Arrays (F : Type) := Grid F × Mem (Data ℕ)
abbrev Marked (F : Type) := Arrays F × Arc

structure Sheet (F : Type) [Field F] where
  R : Type
  C : Type
  [de : DecidableEq C]
  rc : R → ℕ
  cc : C → ℕ
  rinj : Function.Injective rc
  cinj : Function.Injective cc
  M : R → C → F
  D : C → List R
  support : HubCut.Supports M D
  grid : Grid F
  col : Mem (Data ℕ)
  entry : ∀ i j, grid (rc i) (cc j) = M i j
  column : ∀ j, col (cc j) = Reel.image 0 rc (D j)
attribute [instance] Sheet.de

def Sheet.input (s : Sheet F) : Arrays F := (s.grid,s.col)

structure Pair (F : Type) [Field F] where
  s : Sheet F
  x : s.C
  y : s.C

namespace Pair

def raw (p : Pair F) : Marked F := (p.s.input,p.s.cc p.x,p.s.cc p.y)
def cost (p : Pair F) : ℝ := ((p.s.D p.x).length:ℝ) + 1
def sample (p : Pair F) := pool p.s.D p.x p.y
def found (p : Pair F) := probe p.s.M p.s.D p.x p.y

omit [DecidableEq F] in
theorem budget : Budget (cost (F := F)) := by intro i;unfold cost; simp

theorem left :
    Paid F (raw (F := F)) (fun p => Reel.image 0 p.s.rc (p.s.D p.x)) cost := by
  let v := Fixed.var (F := F) (X := Marked F)
  exact ((v.fst.snd.get v.snd.fst).paid raw budget).congr (fun p => p.s.column _)

theorem right :
    Paid F (raw (F := F)) (fun p => Reel.image 0 p.s.rc (p.s.D p.y)) cost := by
  let v := Fixed.var (F := F) (X := Marked F)
  exact ((v.fst.snd.get v.snd.snd).paid raw budget).congr (fun p => p.s.column _)

theorem paid_sample :
    Paid F (raw (F := F)) (fun p => Reel.image 0 p.s.rc p.sample) cost := by
  have k := (left (F := F)).fst.thenFixed (Fixed.var.inc (.num 1)) budget
  have b := (Fixed.num 0).paid (F := F) (raw (F := F)) budget
  have u := (b.pair (k.pair right)).seq (paid_clip _ _ _ budget
    (fun i => by simp [cost]))
  apply ((left.pair u).seq (paid_concat _ _ budget (fun i => by simp [cost]))).congr
  intro i
  rw [clip_eq,concat_eq]
  rfl

end Pair

end NR53.Transfer
