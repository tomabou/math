import WLMI.NumberHeight.IndexProof

/-! # Bounds for the integer computations in a product layout -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

macro "shape_fit" : tactic =>
  `(tactic| repeat' first | apply And.intro | exact True.intro | assumption | exact Nat.zero_le _)

def placeDepth (d : ℕ) :=
  depth (tree (placeCode (K:=ℚ) (m:=1) (n:=1) 1 d).program)
def undoDepth (d : ℕ) :=
  depth (tree (undoCode (K:=ℚ) (P:=1) (by decide) 1 1 d).program)
def configDepth (d : ℕ) :=
  depth (tree (arrangeCode (K:=ℚ) (N:=1) d 1 1 1).program)

theorem place_fit (K : Type) [Field K] [DecidableEq K] (m n : ℕ)
    (hp : P ≤ 2^b) (hd : d ≤ 2^b) :
    Well b (tree (placeCode (K:=K) (m:=m) (n:=n) P d).program) := by
  have hdf : d-1 ≤ 2^b := le_trans (Nat.sub_le _ _) hd
  shape_fit

theorem undo_fit (K : Type) [Field K] [DecidableEq K] (hp : 0 < P)
    (hm : m ≤ 2^b) (hn : n ≤ 2^b) (hd : d ≤ 2^b) :
    Well b (tree (undoCode (K:=K) hp m n d).program) := by
  have hdf : d-1 ≤ 2^b := le_trans (Nat.sub_le _ _) hd
  shape_fit

theorem config_fit (K : Type) [Field K] [DecidableEq K] (N : ℕ) (hu : u ≤ 2^b)
    (hm : m ≤ 2^b) (hn : n ≤ 2^b) (hd : d ≤ 2^b) :
    Well b (tree (arrangeCode (K:=K) (N:=N) d u m n).program) := by
  have hdf : d-1 ≤ 2^b := le_trans (Nat.sub_le _ _) hd
  shape_fit

end WLMI.ThreadBits.Indexing
