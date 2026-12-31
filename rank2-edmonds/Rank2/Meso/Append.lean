import Rank2.Meso.AppendMatrix

/-! Append a correction without materializing the full tables. Heights of the stored factors do not grow. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

def append (m n p a s : ℕ) : Code (Both (Held m n p a) (Change m n p s)) (Held m n p (a+s)) :=
  let y : Code (Both (Held m n p a) (Change m n p s)) (Change m n p a) :=
    .seq .fst .snd
  .pair (.seq .fst .fst)
    (.pair (stackCols (.seq y .fst) (.seq .snd .fst))
    (.pair (stackCols (.seq (.seq y .snd) .fst) (.seq (.seq .snd .snd) .fst))
    (.pair (stackRows (.seq (.seq (.seq y .snd) .snd) .fst) (.seq (.seq (.seq .snd .snd) .snd) .fst))
      (stackRows (.seq (.seq (.seq y .snd) .snd) .snd) (.seq (.seq (.seq .snd .snd) .snd) .snd)))))

theorem append_work (hn : n ≤ 4*width m) (hp : p ≤ 4*width m) (a : ℕ) :
    matCost (Fintype.card (Fin n)) (Fintype.card (Line a)) 4 +
      (matCost (Fintype.card (Line m)) (Fintype.card (Line a)) 4 +
      (matCost (Fintype.card (Line a)) (Fintype.card (Line m)) 4 +
      matCost (Fintype.card (Line a)) (Fintype.card (Fin p)) 4)) ≤ 200*width m*width a := by
  simp only [matCost,Fintype.card_fin,line_size,width] at *
  nlinarith [Nat.mul_le_mul_right a hn,Nat.mul_le_mul_right a hp]

theorem append_ok (hn : n ≤ 4*width m) (hp : p ≤ 4*width m)
    (ha : Base g h A L C R) (hf : Low g h (Change m n p s) F) :
    ∃ A', Meets ((append m n p a s).run (height g) (A,F)) A'
        (200*width m*width (a+s)) h ∧
      Base g h A' (L+Matrix.of F.1*Matrix.of F.2.2.1)
        (C+Matrix.of F.2.1*Matrix.of F.2.2.1) (R+Matrix.of F.2.1*Matrix.of F.2.2.2) := by
  have ht := Cost.fst ha.low F
  have hu := Cost.snd A hf
  have h₁ := stackCols_ok ht.right.left hu.left
  have h₂ := stackCols_ok ht.right.right.left hu.right.left
  have h₃ := stackRows_ok ht.right.right.right.left hu.right.right.left
  have h₄ := stackRows_ok ht.right.right.right.right hu.right.right.right
  have hs := h₁.pair (h₂.pair (h₃.pair h₄))
  have hm := ht.left.pair hs
  refine ⟨_,hm.run.weaken ?_ (by omega),ha.dense,hs.low.mono (by omega),?_,?_,?_⟩
  · exact (zero_add _).le.trans (append_work hn hp (a+s))
  · rw [ha.left,add_assoc]
    exact congrArg (Matrix.of A.1.1 + ·) (cols_rows _ _ _ _).symm
  · rw [ha.core,add_assoc]
    exact congrArg (Matrix.of A.1.2.1 + ·) (cols_rows _ _ _ _).symm
  · rw [ha.right,add_assoc]
    exact congrArg (Matrix.of A.1.2.2 + ·) (cols_rows _ _ _ _).symm

theorem applied_ok (hn : n ≤ 4*width m) (hp : p ≤ 4*width m)
    (ha : Base g h A L C R) (hf : Low g h (Change m n p s) F)
    (hc : Applied L C R S σ x y F) :
    ∃ A', Meets ((append m n p a s).run (height g) (A,F)) A'
        (200*width m*width (a+s)) h ∧
      Base g h A' (moveL C S L) (advance C S) (moveR C S R) := by
  have he := append_ok hn hp ha hf
  rw [hc.left,hc.core,hc.right] at he
  exact he

end Delay
end Rank2.Meso
