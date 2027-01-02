import NR15.Tier.Panel
/-! Program for the two-sided unbounded outer dimensions.
All tile assembly and materialization costs are included. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Panel
open NR53 NR15.Rect
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  (x : I → Box F) (p : ∀ i, 0 < h (x i)) (b : ∀ i, m (x i) ≤ h (x i))
include p b

theorem piece (k : I → ℕ) :
    Paid F (fun i => (x i,k i))
      (fun i => wide (slice (x i) (k i)) (n (x i)+h (x i))) (fun i => unit (x i)) := by
  let A := fun i => (x i,k i)
  let U := fun i => unit (x i)
  have c (i) := per _ (p i)
  have u : Budget U := (Budget.of_nat p).grow c
  have j := Paid.input (F:=F) (a:=A) (T:=U)
  have w : Paid F A (fun i => (slice (x i) (k i)).2.1) U :=
    Fixed.payTab Fixed.left.fst.fst.snd (Fixed.lit (0:F)).empty
      (show Fixed F (fun z : (Box F × ℕ) × ℕ =>
        M z.1.1 (z.1.2*h z.1.1+z.2)) by circuit) _ u c
  have t := j.thenFixed (show Fixed F (fun z : Box F × ℕ => n z.1+h z.1) by circuit) u
  have a := (j.fst.fst.fst.snd.pair j.fst.fst.snd.fst).pair (w.pair j.fst.snd.snd)
  exact (a.pair t).seq ((square_product F (1/4) (by norm_num)).wide (by norm_num)
    (fun i => slice (x i) (k i)) (fun i => n (x i)+h (x i))
    p (fun _ => Nat.le_add_left ..) b b)

theorem paid : Paid F x (fun i => multiply (M (x i)) (N (x i)) (d (x i)) (m (x i)) (n (x i)))
    (fun i => fee (x i)) := by
  let T := fun i => fee (x i)
  let U := fun i => unit (x i)
  let c := fun i => count (x i)
  have u : Budget U := (Budget.of_nat p).grow fun i => per _ (p i)
  have t : Budget T := ((Budget.of_nat (fun i => show 0 < c i from Nat.succ_pos _)).mul u).grow
    fun i => combined _ (p i)
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have v : Paid F x c T := (show Fixed F (fun z : Box F => count z) by circuit).paid _ t
  have r : Paid F x (fun i => parts (x i)) T := by
    apply Paid.tabulate (n:=c) (f:=fun i k => wide (slice (x i) k) (n (x i)+h (x i))) t u 1
      (fun i => by simpa using combined _ (p i)) v ((Fixed.lit (0:F)).empty.empty.paid _ t)
    exact piece (I:=Tick c) (fun i => x i.1) (fun i => p i.1) (fun i => b i.1) (fun i => i.2.val)
  have f : Fixed F (fun z : ((Box F × Mem (Grid F)) × ℕ) × ℕ =>
      z.1.1.2 (z.1.2/h z.1.1.1) (z.1.2%h z.1.1.1) z.2) := by circuit
  exact ((a.pair r).seq (Fixed.payRect Fixed.left.fst.fst.fst Fixed.left.fst.snd.snd f _ t
    (fun i => room (p i)))).congr (fun i => parts_eq _ (p i))

end NR15.Tier.Panel
