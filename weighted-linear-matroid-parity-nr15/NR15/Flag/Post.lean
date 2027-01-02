import NR15.Flag.Rearm

/-! Reassemble the updated postorder including a zero-action job. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Post
open NR53 Replace Postorder
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {s δ : ℝ}

theorem paid_solve (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : I → Postorder.Job F) (good : ∀ i, (x i).shape.Sound) :
    Paid F x (fun i => (x i).solve) (fun i => (x i).cost s) := by
  let T := fun i => (x i).cost s
  have b : Budget T := (Job.enough x).grow (fun i => ((x i).bridge hs.le).1)
  let u := fun i => decide ((x i).count = 0)
  have z := Fixed.var (F:=F) (X:=Postorder.Job F)
  have h : Paid F x u T := (z.fst.fst.eq (.num 0)).paid x b
  let y := fun i : {i // u i = true} => x i
  let w := fun i : {i // u i = false} => x i
  have v (i) : 0 < (w i).count := Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  have t := Job.enough y
  have f := Fixed.lit (F:=F) (X:=Postorder.Job F) 0
  have m : Paid F y (fun i => (y i).bare) (fun i => (y i).overhead) :=
    ((((Fixed.num 0).pair f.empty).empty.pair (f.empty.empty.pair f.empty.empty)).paid y t).pair
      ((Job.paid_signed y).pair ((Fixed.bit false).empty.paid y t))
  have p := (Job.paid_arg P hs w v fun i => good i).seq
    ((Rearm.paid_adaptive P hs (fun i => (w i).arg) (fun i => v i) (fun i => Job.positive (good i) (v i))).mono
      (fun i => ((w i).bridge hs.le).2))
  exact (Paid.choose (b:=fun i => (x i).bare) (d:=fun i => Adaptive.solve (x i).arg)
    b h (m.mono (fun i => ((y i).bridge hs.le).1)) p).congr
    (fun i => by simp only [u,decide_eq_true_eq,Job.solve])

abbrev Assembly (F : Type) := (ℕ × ℕ) × Mem Adaptive.Action × Mem (Change F)
def stock (x : Postorder.Job F) : Assembly F := ((x.count,x.width),x.actions,x.solve.1.1)

theorem paid_fresh (x : I → Postorder.Job F) :
    Paid F (fun i => stock (x i)) (fun i => (x i).refreshed) (fun i => (x i).overhead) := by
  let q := fun i => stock (x i)
  have b := Job.enough x
  have v := Fixed.var (F:=F) (X:=Assembly F)
  have y := Fixed.var (F:=F) (X:=Assembly F × ℕ)
  have z := Fixed.var (F:=F) (X:=(Assembly F × ℕ) × ℕ)
  have d := ((Fixed.num (F:=F) (X:=Assembly F) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty))))
  have a := y.fst.snd.fst.get y.snd
  have p := (y.fst.snd.snd.get y.snd).fst
  have g := p.pair ((Fixed.int 0).empty.pair (a.snd.fst.pair (a.snd.snd.pair a.fst)))
  have c (i) : ((x i).count:ℝ) ≤ (x i).overhead :=
    (le_add_of_nonneg_right zero_le_one).trans (x i).sizes.1
  have w (i) : ((x i).width:ℝ) ≤ (x i).overhead :=
    (le_add_of_nonneg_right zero_le_one).trans (x i).sizes.2
  have l := z.fst.fst.snd.snd.get z.fst.snd
  have h := ((z.snd.eq l.fst).by_test (Fixed.lit 1) (Fixed.lit 0)).sub (l.snd.get z.snd)
  have o := v.fst.fst.payRect v.fst.snd h q b fun i =>
    ⟨c i,w i,le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)) (x i).product⟩
  exact Paid.input.fst.fst.pair ((Paid.input.fst.snd.pair
    (v.fst.fst.payTab d g q b c)).pair o)

theorem paid_output (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : I → Postorder.Job F) (good : ∀ i, (x i).shape.Sound) :
    Paid F x (fun i => (x i).output) (fun i => (x i).cost s) := by
  have r := paid_solve P hs x good
  have k (i) := ((x i).bridge hs.le).1
  have t := Paid.input (F:=F) (a:=x) (T:=fun i => (x i).cost s)
  have a := (Job.paid_actions x).mono k
  have m := ((t.fst.fst.pair t.fst.snd.fst.fst).pair (a.pair r.fst.fst)).seq
    ((paid_fresh x).mono k)
  exact m.pair (r.snd.fst.pair r.fst)

def bill (δ : ℝ) (x : Postorder.Job F) (h s : ℕ) :=
  Panel.fee δ h s x.shape.breadth * ((logFactor x.width:ℝ)+1)

theorem paid_refresh (e : 0 < δ) (x : I → Postorder.Job F) (h s : I → ℕ)
    (good : ∀ i, (x i).shape.Sound)
    (limits : ∀ i, Panel.Limits (h i) (x i).shape.mass (s i)) :
    Paid F x (fun i => (x i).refreshed) (fun i => bill δ (x i) (h i) (s i)) := by
  have p := square_product F (δ/2) (by linarith)
  exact (paid_output p (by linarith) x good).fst.mono (fun i =>
    mul_le_mul_of_nonneg_right ((limits i).reads e _) (by positivity))

end NR15.Flag.Post
