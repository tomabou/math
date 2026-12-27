import WLMI.ThreadBits.Laws
import WLMI.BodyHeight.Marks

/-! # Real operands verified independently of the implementation of field arithmetic

The control flow may depend on field results. The checker accepts no
nonlinear field or natural instruction.
-/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight Twin WeightBits
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {k : ℕ} {x : V} {m : Mark}

def Priced (k : ℕ) (x : V) := costReal x.weight ≤ 2^k

theorem price_zero (k : ℕ) : costReal 0 ≤ 2^k := by
  rw [←Rat.cast_zero (α:=ℝ),costReal_cast]
  simpa [magnitude] using (Nat.one_le_two_pow (n:=k))

theorem price_cast {q : ℚ} (hq : WeightBits.Height q k) : costReal (q:ℝ) ≤ 2^k := by
  rw [costReal_cast]
  exact magnitude_le.mpr hq

namespace Machine
theorem marked (C : Machine K) (c : Twin.Tree) (h : Mark.Holds (Priced k) m x) :
    Mark.Holds (Priced k) (Mark.info c m) (C.out c x) := by
  induction c generalizing m x with
  | atom o =>
    by_cases ho : ordinary o = true
    · rw [C.out_atom ho]
      exact Mark.project o h
    · cases o <;> first | exact True.intro | exact False.elim (ho rfl)
  | pair a b i j =>
    rw [C.out_pair]
    exact ⟨i h,j h⟩
  | seq a b i j => rw [C.out_seq]; exact j (i h)
  | branch c a b _ i j =>
    rw [Mark.info]
    split
    · next hm =>
      rw [C.out_branch]
      rw [Bool.and_eq_true] at hm
      obtain ⟨ha,hb⟩ := hm
      split
      · exact (i h).args ha
      · exact (j h).args hb
    · trivial
  | _ => trivial
end Machine

namespace Laws

theorem real_times (L : Laws C)
    (h : costReal x.fst.weight ≤ 2^k ∨ costReal x.snd.weight ≤ 2^k) :
    C.safe k (.atom .rtimes) x := L.numeric rfl (min_le_iff.mpr h)

theorem real_inv (L : Laws C) (h : costReal x.weight ≤ 2^k) :
    C.safe k (.atom .rinv) x := L.numeric rfl h

theorem nat_times (L : Laws C) (h : x.fst.natural ≤ 2^k ∨ x.snd.natural ≤ 2^k) :
    C.safe k (.atom .nmul) x := L.numeric rfl (min_le_iff.mpr h)

def selector : Twin.Tree → Bool
  | .atom .kmul | .atom .kinv | .atom .nmul => false
  | .atom _ => true
  | .seq a b | .pair a b => selector a && selector b
  | .table _ a | .alarm _ a => selector a
  | .branch a b c | .option a b c | .sum a b c | .unwind a b c =>
      selector a && selector b && selector c
  | .stream _ a b | .fold _ a b | .repeatUntil _ a b => selector a && selector b

theorem checked_atom (L : Laws C) (o : Instruction) (h : Mark.Holds (Priced k) m x)
    (ho : m.allowed o) (hs : selector (.atom o)) : C.safe k (.atom o) x := by
  have hh := Mark.leaf_ok m o h (price_zero k) (price_zero k) ho
  cases o <;> first | exact C.free rfl | exact L.real_times hh | exact L.real_inv hh | cases hs

theorem checked (L : Laws C) (c : Twin.Tree) (h : Mark.Holds (Priced k) m x)
    (hc : Mark.check c m) (hs : selector c) : C.safe k c x := by
  induction c generalizing m x with
  | atom a => exact L.checked_atom a h hc hs
  | pair a b i j =>
    rw [Mark.check,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true] at hs
    exact C.pair (i h hc.1 hs.1) (j h hc.2 hs.2)
  | seq a b i j =>
    rw [Mark.check,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true] at hs
    exact C.seq (i h hc.1 hs.1) (j (C.marked a h) hc.2 hs.2)
  | branch c a b l i j =>
    rw [Mark.check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true,Bool.and_eq_true] at hs
    exact C.branch (l h hc.1.1 hs.1.1) (i h hc.1.2 hs.1.2) (j h hc.2 hs.2)
  | sum c a b l i j =>
    rw [Mark.check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true,Bool.and_eq_true] at hs
    exact L.sum (l h hc.1.1 hs.1.1)
      (fun _ _ => i (m:=.pair m .any) ⟨h,trivial⟩ hc.1.2 hs.1.2)
      (fun _ _ => j (m:=.pair m .any) ⟨h,trivial⟩ hc.2 hs.2)
  | option c a b l i j =>
    rw [Mark.check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true,Bool.and_eq_true] at hs
    exact L.option (l h hc.1.1 hs.1.1) (fun _ => i h hc.1.2 hs.1.2)
      (fun _ _ => j (m:=.pair m .any) ⟨h,trivial⟩ hc.2 hs.2)
  | unwind c a b l i j =>
    rw [Mark.check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true,Bool.and_eq_true] at hs
    exact L.unwind (fun _ _ => True) (l h hc.1.1 hs.1.1) (i h hc.1.2 hs.1.2) trivial
      (fun _ _ _ _ => ⟨j (m:=.pair m .any) ⟨h,trivial⟩ hc.2 hs.2,trivial⟩)
  | table n a i =>
    rw [Mark.check] at hc
    rw [selector] at hs
    exact C.table (fun _ => i (m:=.pair m .any) ⟨h,trivial⟩ hc hs)
  | fold n a b i j =>
    rw [Mark.check,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true] at hs
    exact C.fold_all (i h hc.1 hs.1) (fun _ _ => j (m:=.pair m .any) ⟨h,trivial⟩ hc.2 hs.2)
  | stream n a b i j =>
    rw [Mark.check,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true] at hs
    exact L.stream (fun _ _ => True) (i h hc.1 hs.1) trivial
      (fun _ _ _ _ => ⟨j (m:=.pair m .any) ⟨h,trivial⟩ hc.2 hs.2,trivial⟩)
  | repeatUntil n a b i j =>
    rw [Mark.check,Bool.and_eq_true] at hc
    rw [selector,Bool.and_eq_true] at hs
    exact L.repeatUntil (fun _ _ => True) (i h hc.1 hs.1) trivial
      (fun _ _ _ _ => ⟨j (m:=.pair m .any) ⟨h,trivial⟩ hc.2 hs.2,fun _ _ => trivial⟩)
  | alarm n a i =>
    rw [Mark.check] at hc
    rw [selector] at hs
    exact L.alarm (i h hc hs) n

end Laws
end WLMI.ThreadBits
