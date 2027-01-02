import NR53.PairTry
import NR53.PeekCost

/-! Price of the entire two-pivot attempt. The two residual
computations are sequential and separately charged. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}

theorem fixed_accept : Fixed F (fun x : ℕ × Local F × Step F => accept x.1 x.2.1 x.2.2) := by
  have v := Fixed.var (F := F) (X := ℕ × Local F × Step F)
  have z := v.snd.fst
  have d := v.snd.snd
  have f := d.snd.fst
  have g := d.snd.snd
  have m := (z.fst.fst.put v.fst (.bit true)).pair
    ((z.fst.snd.put f.fst (.bit false)).put g.fst (.bit false))
  exact d.fst.branch (m.pair (fixed_push (fixed_push z.snd f) g)) z

theorem paid_test (r : I → ℕ) (z : I → Local F) (i : I → ℕ)
    (hr : ∀ j, 0 < r j) (le : ∀ j, (r j:ℝ) ≤ T j)
    (sum : ∀ j, ((subtotal (z j).2 + 1:ℕ):ℝ) * r j ≤ T j) :
    Paid F (fun j => (r j,z j,i j)) (fun j => test (r j) (z j) (i j)) T := by
  have h := (Budget.of_nat hr).grow le
  let A := ℕ × Local F × ℕ
  let a : I → A := fun j => (r j,z j,i j)
  have v := Fixed.var (F := F) (X := A)
  have s := v.snd.fst.fst.snd
  have m := (Fixed.num 2).times v.snd.snd
  have inp := v.fst.pair (s.pair (v.snd.fst.snd.pair m))
  have e := (inp.paid a h).seq (paid_peek r _ _ _ hr le (fun j =>
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _))
      (Nat.cast_nonneg _)) (sum j)))
  have y := Fixed.var (F := F) (X := A × Bool × Pin F)
  have l := y.fst.snd.fst
  have f := y.snd.snd
  have args := y.fst.fst.pair ((l.fst.snd.put f.fst (.bit false)).pair
    ((fixed_push l.snd f).pair (((Fixed.num 2).times y.fst.snd.snd).inc (.num 1))))
  have t := Paid.input (F := F) (T := T) (a := a)
  have b := ((t.pair e).thenFixed args h).seq (paid_peek r _ _ _ hr le sum)
  have k := Fixed.var (F := F) (X := Bool × Bool)
  have flag := (e.fst.pair b.fst).thenFixed (k.fst.both k.snd) h
  exact (t.snd.snd.pair (t.snd.fst.pair
    (flag.pair (e.snd.pair b.snd)))).thenFixed fixed_accept h

end NR53.Ordinary.Greedy
