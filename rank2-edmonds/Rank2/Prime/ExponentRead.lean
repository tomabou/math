import Rank2.Prime.ExponentPencil

/-! Reading the three masks and the input tapes to form the constant block.
Budget and scalar height are checked on the very same execution. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Code Run

variable {n p m k r b w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {y : Primal.Report n p m} {s t : Support m}

abbrev Source (n p m : ℕ) := Both (Data n p m) (Primal.Record n p m)

def label : Code (Source n p m) (Mask m) := .seq .snd (.seq .snd .fst)

def rows : Code (Source n p m) (Mask n) := .seq .snd (.seq .snd (.seq .snd .fst))

def columns : Code (Source n p m) (Mask p) := .seq .snd (.seq .snd (.seq .snd .snd))

def read : Axis n m → Axis p m → Code (Source n p m) Scalar
  | .inl _, .inl _ => .lit false
  | .inl q, .inr j =>
    .cond (atIdx columns j)
      (.sub (.lit false) (get (atIdx (.seq .fst (.seq .snd .snd)) q.1) q.2 j)) (.lit false)
  | .inr i, .inl q =>
    .cond (atIdx rows i)
      (.cond (atIdx label q.1)
        (get (atIdx (.seq .fst (.seq .snd .fst)) q.1) i q.2) (.lit false)) (.lit false)
  | .inr i, .inr j =>
    .cond (atIdx rows i)
      (.cond (atIdx columns j) (get (.seq .fst .fst) i j) (.lit false)) (.lit false)

theorem read_ok (ha : InputBound g b a) (y : Primal.Report n p m) (x : Axis n m) (z : Axis p m) :
    Meets ((read x z).run (height g) (a,y)) (constant a y x z) 12 (b+5) ∧
      height g (constant a y x z) ≤ b+5 := by
  have hz := height_zero g
  rcases x with q | i <;> rcases z with u | j
  · exact ⟨⟨rfl,(by decide : 1 ≤ 12),hz.trans (by omega)⟩,hz.trans (by omega)⟩
  · have hx : height g (a.2.2 q.1 q.2 j) ≤ b := ha.2.2 q j
    have hw := height_sub hz hx
    rw [zero_sub] at hw
    cases hj : y.2.2.2 j <;>
      simp [read,constant,columns,atIdx,Code.get,Code.sub,Code.run,Meets,Run.bind,Run.pure,
        Run.step,Arith.cost,Arith.eval,hj] <;> omega
  · have hx : height g (a.2.1 u.1 i u.2) ≤ b := ha.2.1 i u
    cases hi : y.2.2.1 i <;> cases hu : y.2.1 u.1 <;>
      simp [read,constant,rows,label,atIdx,Code.get,Code.run,Meets,Run.bind,Run.pure,
        Run.step,hi,hu] <;> omega
  · have hx : height g (a.1 i j) ≤ b := ha.1 i j
    cases hi : y.2.2.1 i <;> cases hj : y.2.2.2 j <;>
      simp [read,constant,rows,columns,atIdx,Code.get,Code.run,Meets,Run.bind,Run.pure,
        Run.step,hi,hj] <;> omega

end Rank2.Exponent

