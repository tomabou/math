import WLMI.BodyHeight.Prior

/-! # Deciding that a generated subtree requires no operand witnesses -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d : ℕ} {x : V} {L : List Event} {c : Twin.Tree}

def plain : Instruction → Bool
  | .nmul | .rtimes | .rinv => false
  | _ => true

def plainTree : Twin.Tree → Bool
  | .atom o => plain o
  | .seq a b | .pair a b => plainTree a && plainTree b
  | .table _ a | .alarm _ a => plainTree a
  | .branch a b c | .option a b c | .sum a b c | .unwind a b c =>
      plainTree a && plainTree b && plainTree c
  | .stream _ a b | .fold _ a b | .repeatUntil _ a b => plainTree a && plainTree b

theorem plainTree.checked (h : plainTree c = true) : Atoms Ordinary c := by
  induction c with
  | atom o => cases o <;> first | exact fun _ _ => trivial | cases h
  | seq _ _ i j | pair _ _ i j | stream _ _ _ i j | fold _ _ _ i j | repeatUntil _ _ _ i j =>
    rw [plainTree,Bool.and_eq_true] at h
    exact ⟨i h.1,j h.2⟩
  | branch _ _ _ i j k | option _ _ _ i j k | sum _ _ _ i j k | unwind _ _ _ i j k =>
    rw [plainTree,Bool.and_eq_true,Bool.and_eq_true] at h
    exact ⟨i h.1.1,j h.1.2,k h.2⟩
  | table _ _ i | alarm _ _ i => exact i h

theorem plain_tame (h : plainTree c = true) : Tame w u d c := Tame.of_atoms (plainTree.checked h)

theorem plain_segment (h : plainTree c = true) (g : Segment w u d L) :
    Segment w u d (L ++ ev c x) := (plain_tame h).after g x

end WLMI.BodyHeight
