import NR15.Canvas.Bridge

/- Adapted from WideLabShortCollect. The argument builder invokes
Canvas.paid_vectors, which emits only the requested scalar entries. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Canvas
open NR53 NR53.Replace NR53.Replace.Partial NR53.Postorder
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {s : ℝ}

theorem canvas_paid_input (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Postorder.Job F) (d : ι → ℕ) (pos : ∀ i, 0 < (z i).count)
    (good : ∀ i, Grounded (z i) (d i)) :
    Paid F z (fun i => (z i).arg) (fun i => passCharge s (z i) (d i)) := by
  have m (i) := (overhead_cost s (z i) (d i))
  have b := (Job.enough z).grow m
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => passCharge s (z i) (d i))
  have a := (Job.paid_actions z).mono m
  have g := ((Job.paid_signed z).mono m).pair ((Fixed.bit false).empty.paid z b)
  have v := paid_vectors P hs z d good pos
  exact (y.fst.fst.pair (y.fst.snd.fst.fst.pair (a.pair ((Job.paid_bids z).mono m)))).pair (g.pair v)

theorem canvas_paid_task (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Job F × Grid ℤ)
    (d : ι → ℕ) (pos : ∀ i, 0 < (q i).1.count) (good : ∀ i, Grounded (q i).1 (d i)) :
    Paid F q (fun i => (q i).1.together (q i).2)
      (fun i => passCharge s (q i).1 (d i)) := by
  let z := fun i => (q i).1
  have a := Paid.input (F:=F) (a:=q) (T:=fun i => passCharge s (z i) (d i))
  have b := (Job.enough z).grow (fun i => (overhead_cost s (z i) (d i)))
  have v := (a.fst.seq (canvas_paid_input P hs z d pos good)).pair a.snd
  have w := Fixed.var (F:=F) (X:=Adaptive.Input F × Grid ℤ)
  have f := Fixed.var (F:=F) (X:=(Adaptive.Input F × Grid ℤ) × ℕ)
  have row := (f.fst.fst.fst.snd.snd.fst.get f.snd).pair (f.fst.snd.get f.snd)
  have base := (((Fixed.bit (F:=F) (X:=Adaptive.Input F × Grid ℤ) false).empty.pair
    ((Fixed.int 0).pair (Fixed.int 0))).pair (Fixed.int 0).empty)
  have n (i) : ((z i).count:ℝ) ≤ passCharge s (z i) (d i) :=
    (le_add_of_nonneg_right zero_le_one).trans (((z i).sizes.1).trans (overhead_cost s (z i) (d i)))
  have r := v.seq (w.fst.fst.fst.payTab base row _ b n)
  have l := Fixed.var (F:=F) (X:=Postorder.Job F)
  have u := Fixed.var (F:=F) (X:=Postorder.Job F × ℕ)
  have b₀ := a.fst.seq (l.fst.fst.payTab (Fixed.int 0).empty
    (u.fst.fst.snd.fst.snd.get u.snd).snd.fst _ b n)
  exact (v.fst.fst.fst.pair (v.fst.fst.snd.fst.pair (r.pair b₀))).pair v.fst.snd


open Adaptive
theorem canvas_paid_positive (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Pass F) (d : ι → ℕ)
    (good : ∀ i, Trusted (q i) (d i)) (a : ∀ i, 0 < (q i).1.count) :
    Paid F q (fun i => (Delayed.written ((q i).1.together (q i).2),
      (Delayed.solve ((q i).1.together (q i).2)).2.1))
      (fun i => passCharge s (q i).1 (d i)) := by
  have u := canvas_paid_task P hs q d a (fun i => (good i).ground)
  have v := (Paid.input (a:=q)).fst.seq ((Job.paid_shape (fun i => (q i).1)).mono
    (fun i => overhead_cost s (q i).1 (d i)))
  exact (v.pair u).seq ((paid_receipt (fun i => (q i).1.shape)
    (fun i => (q i).1.together (q i).2) d (fun i => (good i).valid (a i)) a
    (fun i => Job.positive (good i).ground.sound (a i))).mono (fun i => effort_cost ..))

/-! Include the empty case in the paid compressed pass. -/
theorem canvas_paid_collect (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Pass F) (d : ι → ℕ) (good : ∀ i, Trusted (q i) (d i)) :
    Paid F q (fun i => (q i).1.collect (q i).2)
      (fun i => passCharge s (q i).1 (d i)) := by
  let z := fun i => (q i).1
  have v := Fixed.var (F:=F) (X:=Postorder.Pass F)
  have b := (Job.enough z).grow (fun i => overhead_cost s (z i) (d i))
  let t := fun i => decide ((z i).count = 0)
  have h : Paid F q t (fun i => passCharge s (z i) (d i)) :=
    (v.fst.fst.fst.eq (.num 0)).paid q b
  let D := {i // t i = false}
  let x := fun i : D => q i
  have a (i : D) : 0 < (x i).1.count :=
    Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  have y := Job.paid_empty (fun i : {i // t i = true} => q i)
  have f := canvas_paid_positive P hs x (fun i => d i) (fun i => good i) a
  exact (Paid.choose (b:=fun i => (z i).emptyReceipt)
    (d:=fun i => (Delayed.written ((z i).together (q i).2),
      (Delayed.solve ((z i).together (q i).2)).2.1)) b h
    (y.mono (fun i => overhead_cost s (z i) (d i))) f).congr
    (fun i => by simp only [t,z,decide_eq_true_eq,Job.collect])

end NR15.Canvas
