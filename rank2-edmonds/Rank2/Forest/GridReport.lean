import Rank2.Forest.GridFeedback

/-! Read both masks and extract the row and column labels at the
final point. Decoding uses only the prescribed scalar, zero and one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code Primal

variable {K : Type} [Field K] [DecidableEq K] {m n p N w H G b : ℕ}
    {x : Fin m → K} {g : Gauge K} {a : Data n p m K} {α : K}
    {y : Report n p m} {full : Bool}

def marked (α : K) (x : Fin m → K) : Support m := fun i => decide (x i = α)

theorem decode_eq (hr : Realization full a y x) (ha : Third α)
    (hx : ∀ i, Allowed α (x i)) : decode α (y,marked α x) = x := by
  funext i
  simp only [decode,marked,← hr.2.2.1 i,decide_eq_true_eq]
  rcases hx i with h|h|h
  · simp [h]
  · simp [h,Ne.symm ha.2]
  · simp [h,ha.1]

def markMask (m : ℕ) : Code (Both Scalar (Point m)) (Mask m) :=
  .tab fun i => .isZero (.op .sub (.atIdx .snd i) .fst)

theorem markMask_ok (hx : Stage.Bounded g b x) (hc : height g α ≤ b) :
    Meets ((markMask m).run (height g) (α,x)) (marked α x) (m*6) (b+b+3) := by
  have he (i : Fin m) :
      Meets ((.isZero (.op .sub (.atIdx .snd i) .fst) :
        Code (Both Scalar (Point m)) Flag).run (height g) (α,x)) (marked α x i) 4
        (b+b+3) := by
    simpa [Meets,Code.run,Run.bind,Run.pure,Run.step,atIdx,Arith.cost,Arith.eval,marked,
      sub_eq_zero] using height_sub (hx i) hc
  simpa [Fintype.card_fin,markMask] using Code.tab_meets he

abbrev Session (n p m : ℕ) := Both (Primal.Task n p m) Scalar

def report (q : Scheme N w H G) (n p m : ℕ) : Code (Session n p m) (Response n p m) :=
  .pair (.seq .fst (.seq (finalize (tools q n p m)) .fst))
    (.seq (.pair .snd (.seq .fst (.seq .snd .snd))) (markMask m))

def reportH (N H G b : ℕ) := finalH N H G b + (b+b+3)

theorem report_ok (q : Scheme N w H G) (hi : Fintype.card (Fin n) ≤ N)
    (hj : Fintype.card (Fin p) ≤ N) (hk : Fintype.card (Line m) ≤ N)
    (ha : InputBound g b a) (hx : Stage.Bounded g b x) (hc : height g α ≤ b)
    (h₀ : Third α) (hs : Selected full a (actual x) x)
    (ho : ∀ i, Allowed α (x i)) :
    ∃ Y, Meets ((report q n p m).run (height g) ((a,actual x,x),α)) Y (16*w)
      (reportH N H G b) ∧ Valid full a α Y := by
  obtain ⟨y,he,hr⟩ := finalize_ok ha hx (ready q hi hj hk) hs
  let A : Session n p m K := ((a,actual x,x),α)
  have hp : Meets ((.fst : Code (Session n p m) _).run (height g) A)
      (a,actual x,x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu : Meets ((.fst : Code (Tuple n p m) _).run (height g) (y,x)) y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets ((.pair .snd (.seq .fst (.seq .snd .snd)) :
      Code (Session n p m) (Both Scalar (Point m))).run (height g) A) (α,x) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hw := pair_meets (seq_meets hp (seq_meets he hu)) (seq_meets hv (markMask_ok hx hc))
  refine ⟨_,hw.weaken ?_ (by unfold reportH;omega),?_⟩
  · have := q.area
    have hn := Nat.le_mul_of_pos_left N q.pos
    simp at hk
    unfold finalW;omega
  · rw [Valid,decode_eq hr h₀ ho]
    exact hr

end Rank2.Triple
