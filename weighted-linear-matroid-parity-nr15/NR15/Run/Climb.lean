import NR15.Run.Find
import NR53.PaidLoop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}

namespace Forest
open Finset
variable {S : Finset ℕ} {d : Data} {r : Mem ℕ} {i j a b u v : ℕ}


def climb (d : Data) (i : ℕ) (k : ℕ) := (parent d)^[k] i

theorem paid_climb {T : I → ℝ} {x : I → Data × ℕ × ℕ}
    (o : Budget T) (e : ∀ j, ((x j).2.2:ℝ) ≤ T j) :
    Paid F x (fun j => climb (x j).1 (x j).2.1 (x j).2.2) T := by
  let n := fun j => (x j).2.2
  let s := fun j k => climb (x j).1 (x j).2.1 k
  have f : Fixed F (fun y : ((Data × ℕ × ℕ) × ℕ) × ℕ => parent y.1.1.1 y.2) := by circuit
  refine Paid.loop (s:=s) (n:=n) (U:=fun _ => 1) o (fun _ => le_rfl) 1
    (by simpa [n] using e) Paid.input.snd.snd Paid.input.snd.fst ?_
  exact (f.paid _ (fun _ => le_rfl)).congr fun j => by
    simp only [s,climb,Function.iterate_succ_apply']

theorem pay_climb {X : Type} {a : I → X}
    {d : I → Data} {i n : I → ℕ} {T : I → ℝ}
    (o : Budget T) (w : ∀ j, (n j:ℝ) ≤ T j)
    (pd : Paid F a d T) (pi : Paid F a i T) (pn : Paid F a n T) :
    Paid F a (fun j => climb (d j) (i j) (n j)) T :=
  (pd.pair (pi.pair pn)).seq (paid_climb o w)

theorem Good.hit (g : Good S d r) {i : ℕ} (hi : i ∈ S)
    (e : S.card < 2^k * size d i) : climb d i k = r i := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,one_mul] at e
    exact False.elim (e.not_ge (g.bound _ hi))
  | succ k ih =>
    rw [climb,Function.iterate_succ_apply]
    by_cases z : r i = i
    · rw [z]
      rw [(g.atRoot _ hi).mpr z]
      exact Function.iterate_fixed ((g.atRoot _ hi).mpr z) _
    rw [← g.flat i hi]
    apply ih (g.closed _ hi)
    rw [pow_succ,mul_assoc] at e
    exact e.trans_le (Nat.mul_le_mul_left _ (g.ascend i hi z))

theorem Good.climb (g : Good S d r) (hi : i ∈ S) (e : S.card < 2^k) :
    climb d i k = r i :=
  g.hit hi (e.trans_le (Nat.le_mul_of_pos_right _ (positive _ _)))


end Forest

end NR15.Run
