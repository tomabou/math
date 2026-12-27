import WLMI.ThreadBits.FitState

/-! # The length table always consists of integers, on any raw input -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

def Lengths (n b : ℕ) (x : V) :=
  ∃ w : Wt n, x = (Shape.wt n).repr w ∧ ∀ i, RealAt 1 b (w i)

theorem ones (R : FitLaws C) (n : ℕ) (x : V) :
    Lengths n 0 (C.out (.table n (.atom .one)) x) := by
  refine ⟨fun _ => 1,?_,fun _ => RealAt.one Nat.one_le_two_pow⟩
  simp only [R.table,C.out_atom (o:=.one) rfl]
  rfl

theorem tabulates (R : FitLaws C) (n : ℕ) (g : Twin.Tree) (x : V)
    (h : ∀ i : Fin n, ∃ r : ℝ, C.out g (.prod x (.nat i.val)) = .real r ∧ RealAt 1 b r) :
    Lengths n b (C.out (.table n g) x) := by
  choose w hw hh using h
  refine ⟨w,?_,hh⟩
  rw [R.table]
  show Twin.Value.array _ = Twin.Value.array (fun i => .real (w i))
  congr 1
  exact funext hw

theorem raised {D : Twin.Tree}
    (h : RealAt 1 b (C.out A x).weight)
    (g : RealAt 1 b (C.out B x).weight) :
    ∃ r : ℝ, C.out (.seq (.pair A (.branch D B (.atom .zero))) (.atom .add)) x =
      .real r ∧ RealAt 1 (b+1) r := by
  rw [C.out_seq,C.out_pair,C.out_branch,C.out_atom (o:=.add) rfl]
  split
  · exact ⟨_,rfl,h.add g⟩
  · rw [C.out_atom (o:=.zero) rfl]
    exact ⟨_,rfl,h.add (RealAt.zero ..)⟩

theorem Lengths.read (h : Lengths n b x) (i : Fin n) :
    RealAt 1 b (x.read i.val).weight := by
  obtain ⟨w,rfl,hw⟩ := h
  change RealAt _ _ ((Twin.Value.array (K:=ℚ) fun i => .real (w i)).read i.val).weight
  rw [Twin.Value.read,dite_eq_left i.isLt]
  exact hw i


theorem updated (R : FitLaws C) (h : Lengths n b x.fst) :
    Lengths n (b+1) (C.out (tree (Ball.weightCode (K:=K) (n:=n)).program) x) := by
  apply tabulates R
  intro i
  apply raised
  · threadOut C; exact h.read i
  · threadOut C; exact h.read i

theorem first (R : FitLaws C) (x : V) :
    Lengths n 1 (C.out (tree (Ball.firstCode (K:=K) (m:=m) (n:=n)).program) x).fst := by
  unfold Ball.firstCode Build.limit
  simp only [Build.pair,Build.seq,Twin.tree,C.out_pair,C.out_seq,Value.fst]
  apply updated R
  exact ones R n x

theorem more (R : FitLaws C) (h : Lengths n b x.fst.fst) :
    Lengths n (b+1) (C.out (tree (Ball.moreCode (K:=K) (m:=m) (n:=n)).program) x).fst := by
  unfold Ball.moreCode Build.limit
  simp only [id,Build.pair,Build.seq,Twin.tree,C.out_pair,C.out_seq,Value.fst]
  apply updated R
  threadOut C
  exact h

end WLMI.ThreadBits.Fitting
