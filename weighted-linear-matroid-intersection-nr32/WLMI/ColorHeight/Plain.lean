import WLMI.ColorHeight.Raw

/-! # Syntactic certificate for the real-free part of the product program -/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits
variable {k : ℕ} {c : Twin.Tree}

def plain : Instruction → Bool
  | .rtimes | .rinv => false
  | _ => true

def plainTree : Twin.Tree → Bool
  | .atom o => plain o
  | .seq a b | .pair a b => plainTree a && plainTree b
  | .table _ a | .alarm _ a => plainTree a
  | .branch a b c | .option a b c | .sum a b c | .unwind a b c =>
      plainTree a && plainTree b && plainTree c
  | .stream _ a b | .fold _ a b | .repeatUntil _ a b => plainTree a && plainTree b

theorem plainTree.checked (h : plainTree c = true) : Atoms Plain c := by
  induction c with
  | atom o => cases o <;> constructor <;> intro he <;> cases he <;> cases h
  | seq _ _ i j | pair _ _ i j | stream _ _ _ i j | fold _ _ _ i j | repeatUntil _ _ _ i j =>
    rw [plainTree,Bool.and_eq_true] at h
    exact ⟨i h.1,j h.2⟩
  | branch _ _ _ i j k | option _ _ _ i j k | sum _ _ _ i j k | unwind _ _ _ i j k =>
    rw [plainTree,Bool.and_eq_true,Bool.and_eq_true] at h
    exact ⟨i h.1.1,j h.1.2,k h.2⟩
  | table _ _ i | alarm _ _ i => exact i h

theorem Safe.simple (h : plainTree c = true) : Safe k c :=
  Safe.of_atoms (plainTree.checked h)

end WLMI.ColorHeight
