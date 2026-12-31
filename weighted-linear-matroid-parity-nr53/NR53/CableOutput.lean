import NR53.CableJob
import NR53.CablePad
import NR53.PostSteps

/-! Build the compressed task from the old archive and the arrival delays. This includes the old-column program and all the bordered kernel computations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Job F} {z : ι → Job F} {s : ℝ}
open Replace
namespace Job

theorem paid_together (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Job F × Grid ℤ)
    (pos : ∀ i, 0 < (q i).1.count) (good : ∀ i, (q i).1.shape.Sound) :
    Paid F q (fun i => (q i).1.together (q i).2)
      (fun i => (q i).1.cost s) := by
  let z := fun i => (q i).1
  have a := Paid.input (F:=F) (a:=q) (T:=fun i => (z i).cost s)
  have b := (enough z).grow (fun i => ((z i).bridge hs.le).1)
  have v := (a.fst.seq (paid_arg P hs z pos good)).pair a.snd
  have w := Fixed.var (F:=F) (X:=Adaptive.Input F × Grid ℤ)
  have f := Fixed.var (F:=F) (X:=(Adaptive.Input F × Grid ℤ) × ℕ)
  have row := (f.fst.fst.fst.snd.snd.fst.get f.snd).pair (f.fst.snd.get f.snd)
  have base := (((Fixed.bit (F:=F) (X:=Adaptive.Input F × Grid ℤ) false).empty.pair
    ((Fixed.int 0).pair (Fixed.int 0))).pair (Fixed.int 0).empty)
  have n (i) : ((z i).count:ℝ) ≤ (z i).cost s :=
    (le_add_of_nonneg_right zero_le_one).trans (((z i).sizes.1).trans ((z i).bridge hs.le).1)
  have r := v.seq (w.fst.fst.fst.payTab base row _ b n)
  have l := Fixed.var (F:=F) (X:=Job F)
  have u := Fixed.var (F:=F) (X:=Job F × ℕ)
  have b₀ := a.fst.seq (l.fst.fst.payTab (Fixed.int 0).empty
    (u.fst.fst.snd.fst.snd.get u.snd).snd.fst _ b n)
  exact (v.fst.fst.fst.pair (v.fst.fst.snd.fst.pair (r.pair b₀))).pair v.fst.snd

/-! Pay for a single adaptive run, storing the answer before the additional rectangular scan. The output log and terminal prices come from this same answer. -/
theorem paid_receipt (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Delayed.Task F)
    (pos : ∀ i, 0 < (q i).1.1) (u : ∀ i, 0 < (q i).1.2.1) :
    Paid F q (fun i => (Delayed.written (q i),(Delayed.solve (q i)).2.1))
      (fun i => WideChoice.tariff s (q i).1.1 ((q i).1.1+(q i).1.2.1)) := by
  let T := fun i => WideChoice.tariff s (q i).1.1 ((q i).1.1+(q i).1.2.1)
  let v := fun i => (q i,Delayed.solve (q i))
  have a := Paid.input (F:=F) (a:=v) (T:=T)
  have b := (a.fst.pair a.snd.fst.fst).seq ((Delayed.paid_book _ pos u).mono
    (fun i => (extra_space (pos i) hs.le).2.2))
  exact (Paid.input.pair (Delayed.paid_more P hs q pos u)).seq (b.pair a.snd.snd.fst)

theorem paid_empty (q : ι → Pass F) :
    Paid F q (fun i => (q i).1.emptyReceipt) (fun i => (q i).1.overhead) := by
  have b := enough (fun i => (q i).1)
  have f := Fixed.lit (F:=F) (X:=Pass F) 0
  have a := ((Fixed.num 0).pair f.empty).empty
  have c := ((Fixed.int 0).pair f).empty.empty
  exact ((a.pair c).paid q b).pair (Paid.input.fst.seq (paid_signed _))

theorem paid_collect (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Pass F) (good : ∀ i, (q i).1.shape.Sound) :
    Paid F q (fun i => (q i).1.collect (q i).2)
      (fun i => (q i).1.cost s) := by
  let z := fun i => (q i).1
  have v := Fixed.var (F:=F) (X:=Pass F)
  have b := (enough z).grow (fun i => ((z i).bridge hs.le).1)
  let t := fun i => decide ((z i).count = 0)
  have h : Paid F q t (fun i => (z i).cost s) :=
    (v.fst.fst.fst.eq (.num 0)).paid q b
  let D := {i // t i = false}
  let x := fun i : D => q i
  have a (i : D) : 0 < (x i).1.count :=
    Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  have y := paid_empty (fun i : {i // t i = true} => q i)
  have u := paid_together P hs x a (fun i => good i)
  have f := u.seq ((paid_receipt P hs (fun i => (x i).1.together (x i).2) a
    (fun i => positive (good i) (a i))).mono (fun i => ((x i).1.bridge hs.le).2))
  exact (Paid.choose (b:=fun i => (z i).emptyReceipt)
    (d:=fun i => (Delayed.written ((z i).together (q i).2),
      (Delayed.solve ((z i).together (q i).2)).2.1)) b h
    (y.mono (fun i => ((z i).bridge hs.le).1)) f).congr
    (fun i => by simp only [t,z,decide_eq_true_eq,collect])

end Job

end NR53.Postorder
