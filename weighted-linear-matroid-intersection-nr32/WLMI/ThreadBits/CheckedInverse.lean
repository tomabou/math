import WLMI.ThreadBits.Fast
import WLMI.ThreadBits.Laws

/-! # Charged diagonal checks and the checked inverse, including singular inputs -/
noncomputable section
namespace WLMI.ThreadBits.Inverse
open WLMI.History WLMI.Height
open WLMI.Twin (tree)
open WLMI.Gauss
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {a d m n r b k t : ℕ}

theorem chosen (A : Mat K m n) (B : Mat K n m) (h : Table C.g A k) :
    C.safe k (tree (Gauss.chosenCode (K:=K) (m:=m) (n:=n)).program)
      (.prod (C.matrix A) (C.matrix B)) := by
  apply C.table; intro i
  apply C.branch
  · apply C.seq
    · apply C.sigma; intro j
      apply C.times_right
      · exact C.free rfl
      · exact C.free rfl
      · simp only [Gauss.cell,Model.Build.read,Model.Build.proj₁,Model.Build.proj₂,Model.Build.pair,
          Model.Build.seq,Model.Build.atom,Twin.tree,Twin.instruction,C.out_pair,C.out_seq,C.out_read,
          C.out_fst,C.out_snd,Twin.Value.fst,Twin.Value.snd,Twin.Value.natural]
        exact C.cells (X:=A) h j i
    · exact C.free rfl
  · exact C.free rfl
  · exact C.free rfl

theorem checked (L : Laws C) {E : Rect K n n t} (A : Sq K n) (h : Table C.g A k)
    (he : Runs C k (tree E.code.program) (C.matrix A) (C.matrix (E.inv A))) :
    C.safe k (tree (Flag.invCode E).program) (C.matrix A) := by
  apply L.option
  · apply Runs.use (.prod (C.matrix A) (C.matrix (E.inv A)))
    · exact (copy C _).pair he
    · apply C.branch
      · exact C.seq (chosen C A (E.inv A) h) (C.free rfl)
      · exact C.free rfl
      · exact C.free rfl
  · intro _
    exact C.free rfl
  · intro _ _
    exact C.free rfl

theorem invert (L : Laws C) (F : MM.Family a a a (a+a+d)) (ha : 0 < a)
    (hr : 0 < r) (hn : n ≤ r) {A : Sq K n} (h : Table C.g A b) :
    C.safe (price C F r b)
      (tree (Flag.invCode (Gauss.fast (K:=K) F ha hr hn hn)).program) (C.matrix A) := by
  apply checked C L A _ (run_fast C F ha hr hn hn (X:=A) h)
  apply h.relax
  have ht : b+C.g.loss+2*r ≤ PivotBits.budget C.g (2*r) b :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold price Product.fee cap width; omega

end WLMI.ThreadBits.Inverse
