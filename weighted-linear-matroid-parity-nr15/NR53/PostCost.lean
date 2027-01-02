import NR53.PostData

/-! Explicit scans for the old pin directory, masks, changed-leaf prices, lengths and postorder price targets. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Job F} {z : ι → Job F} {s : ℝ}

namespace Job
def overhead (x : Job F) := x.shape.overhead
def cost (s : ℝ) (x : Job F) := x.shape.bill s

omit [Field F] [DecidableEq F] in
theorem product (x : Job F) : ((x.count:ℝ)+1)*(x.width+1) ≤ x.overhead := by
  change _ ≤ ((x.count:ℝ)+1)*(x.width+x.count+1:ℝ)
  gcongr
  exact le_add_of_nonneg_right (by positivity)

omit [Field F] [DecidableEq F] in
theorem sizes (x : Job F) :
    (x.count:ℝ)+1 ≤ x.overhead ∧ (x.width:ℝ)+1 ≤ x.overhead := by
  exact ⟨(le_mul_of_one_le_right (by positivity) (by simp)).trans x.product,
    (le_mul_of_one_le_left (by positivity) (by simp)).trans x.product⟩

omit [Field F] [DecidableEq F] in
theorem enough (x : ι → Job F) : Budget (fun i => (x i).overhead) :=
  fun _ => (le_add_of_nonneg_left (by positivity)).trans (sizes _).1

omit [Field F] [DecidableEq F] in
theorem bridge (x : Job F) (hs : 2 ≤ s) :
    x.overhead ≤ x.cost s ∧ WideChoice.tariff s x.count (x.count+x.width) ≤ x.cost s := by
  refine ⟨x.shape.overhead_le hs,le_trans ?_ (le_mul_of_one_le_right (WideChoice.nonneg ..)
    (by simp : (1:ℝ) ≤ logFactor x.shape.width + 1))⟩
  have p : x.count ≤ x.shape.mass := by
    change x.count ≤ x.shape.live.card + 2*x.count + 1
    omega
  have u : x.count+x.width ≤ x.shape.breadth := by
    change x.count+x.width ≤ x.width + 2*x.count + 1
    omega
  exact WideChoice.increase hs p u

theorem paid_shape (z : ι → Job F) :
    Paid F z (fun i => (z i).shape) (fun i => (z i).overhead) := by
  have b := enough z
  have v := Fixed.var (F:=F) (X:=Job F)
  have y := Fixed.var (F:=F) (X:=Job F × ℕ)
  have f := y.fst.fst.snd.fst.snd.get y.snd
  have c (i) : ((z i).count:ℝ) ≤ (z i).overhead :=
    (le_add_of_nonneg_right zero_le_one).trans (sizes _).1
  have a := v.paid z b
  exact (a.fst.fst.pair a.fst.snd.fst.fst).pair
    ((v.fst.fst.payTab (.num 0) f.fst z b c).pair
      ((v.fst.fst.payTab (Fixed.bit false).empty f.snd.snd.snd.snd z b c).pair
        a.snd.snd.fst))

theorem paid_spent (z : ι → Job F × ℕ) :
    Paid F z (fun i => (z i).1.spent (z i).2) (fun i => ((z i).1.width:ℝ)+1) := by
  have a := Fixed.var (F:=F) (X:=Job F × ℕ)
  have t := Fixed.var (F:=F) (X:=((Job F × ℕ) × ℕ) × ℤ)
  have y := t.fst.fst.fst
  have u := y.fst.snd.fst.snd.get t.fst.fst.snd
  have p := (y.snd.snd.fst.get t.fst.snd).both (u.snd.snd.snd.snd.get t.fst.snd)
  exact a.fst.fst.snd.fst.fst.payScan (.int 0)
    (t.snd.plus (p.branch (y.snd.fst.get t.fst.snd) (.int 0)))
    z (fun _ => by simp) (fun _ => le_add_of_nonneg_right zero_le_one)

theorem paid_actions (z : ι → Job F) :
    Paid F z (fun i => (z i).actions) (fun i => (z i).overhead) := by
  let n := fun i => (z i).count
  let U := fun i => ((z i).width:ℝ)+1
  have b := enough z
  have a := Fixed.var (F:=F) (X:=Job F)
  refine Paid.tabulate (n:=n) (U:=U) (base:=fun _ => (((fun _ => false),0,0) :
    Replace.Adaptive.Action)) b (fun _ => by simp [U]) 1 ?_ (a.fst.fst.paid z b)
    (((Fixed.bit false).empty.pair ((Fixed.int 0).pair (Fixed.int 0))).paid z b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by unfold U; positivity)) (product _)
  · let x := fun i : Tick n => (z i.1,i.2.val)
    have v := Fixed.var (F:=F) (X:=(Job F × ℕ) × ℤ)
    have d := (v.fst.fst.fst.snd.fst.snd.get v.fst.snd).snd.snd
    exact (Paid.input.pair (paid_spent x)).thenFixed
      (d.snd.snd.pair ((d.fst.minus v.snd).pair d.snd.fst))
      (fun _ => le_add_of_nonneg_left (by positivity))

end Job

end NR53.Postorder
