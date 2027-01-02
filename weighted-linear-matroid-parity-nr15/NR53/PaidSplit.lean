import NR53.Paid
import NR53.FixedLogic

/-! Case analysis with an executable scalar test, using only the
paid branch that actually runs on the given input. -/
set_option autoImplicit false
namespace NR53
variable {F X Y : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem Fixed.atMost {a b : X → ℕ} (h : Fixed F a) (k : Fixed F b) :
    Fixed F fun i => decide (a i ≤ b i) :=
  (k.lt h).neg.congr (fun i => by
    by_cases e : b i < a i
    · simp [e,not_le.mpr e]
    · simp [e,le_of_not_gt e])

theorem Paid.test {x : I → X} {y : I → Y} {p : I → Prop} [DecidablePred p]
    (h : Budget T) (g : Paid F x (fun i => decide (p i)) T)
    (a : Paid F (fun i : {i // p i} => x i) (fun i => y i) (fun i => T i))
    (b : Paid F (fun i : {i // ¬p i} => x i) (fun i => y i) (fun i => T i)) :
    Paid F x y T := by
  apply (Paid.choose (b := y) (d := y) h g
    (a.pull (fun i : {i // decide (p i) = true} => ⟨i.val,of_decide_eq_true i.property⟩))
    (b.pull (fun i : {i // decide (p i) = false} => ⟨i.val,of_decide_eq_false i.property⟩))).congr
  intro i
  simp

end NR53
