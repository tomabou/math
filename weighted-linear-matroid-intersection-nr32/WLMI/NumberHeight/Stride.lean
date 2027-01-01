import WLMI.NumberHeight.Tasks

/-! # The stride of each pass and its fixed-exponent power calculation -/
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
variable {H M S : ℕ}

theorem timesRight (L : Laws C) (hp : C.safe k p x)
    (hq : PivotBits.TraceCheck.plain q = true) (h : (C.out q x).natural ≤ 2^k) :
    C.safe k (.seq (.pair p q) (.atom .nmul)) x := by
  apply C.seq (C.pair hp (C.free hq))
  rw [C.out_pair]
  exact L.numeric rfl ((Nat.min_le_right _ _).trans h)

theorem power (L : Laws C) (d : ℕ) (h : H ≤ 2^k) :
    C.safe k (tree (powCode (K:=K) d).program) (.nat H) := by
  apply C.fold_all (C.free rfl)
  intro i y
  apply C.seq (C.free rfl)
  apply timesRight L (C.free rfl) rfl
  simp only [countIn,Build.limit]
  threadOut C
  exact h

theorem value_power (C : Machine K) (d H : ℕ) :
    C.out (tree (powCode (K:=K) d).program) (.nat H) = .nat (H^d) :=
  C.repr (p:=powCode d) (Twin.Proofs.WLMI.Design.Power.powCode C.link d) H

theorem nat_result (C : Machine K) (p q : Twin.Tree) (x : V) :
    C.out (.seq (.pair p q) (.atom .nmul)) x =
      .nat ((C.out p x).natural * (C.out q x).natural) := by
  rw [C.out_seq,C.out_pair,C.out_atom (o:=.nmul) rfl]
  rfl

end WLMI.ThreadBits.Indexing
