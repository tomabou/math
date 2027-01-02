import NR15.Ice.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ice

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew NR53.Branched.Rescan.Period
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages.Compressed
open NR53.Contacts.Remap NR53.Phys.Reader.Collect.Balance
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m N H D : I → ℕ} {U : I → ℝ}
  {k n h d p : ℕ} {y : Cabinet F} {b : Tableau F} {t : ℝ}

variable {z₀ : I → Cabinet F}
open NR15.Bar (Grant PaidRead charge)

open NR53.Ordinary

theorem pay_stage (e : ∀ i, Match (z i) (z₀ i)) (t : ∀ i, Grant (m i) (z i) (x i) (N i) (H i) (D i) (U i))
    (w : ∀ i, (m i:ℝ) ≤ U i) (c : ∀ i, mapPrice (m i) (z i) (x i) ≤ U i) :
    Paid F (fun i => (m i,z₀ i,x i)) (fun i =>
      ((pressed (m i) (z i) (x i)).1,(pressed (m i) (z i) (x i)).2.1,
        stageMap (m i) (z i) (x i))) U := by
  let a := fun i => (m i,z₀ i,x i)
  have b : Budget U := fun i => (t i).one
  have p := Paid.input (F:=F) (a:=a) (T:=U)
  have y := p.snd.seq (pay_pressed e t)
  have r := (p.fst.pair y.snd.fst).seq (Observed.paid_layout b w (fun i => (pressed (m i) (z i) (x i)).2.1))
  have u := (r.pair y.snd.snd).seq ((Refill.Fast.paid_spans _).mono c)
  exact y.fst.pair (y.snd.fst.pair u)

/-! Package the observed keys and lower matrix in one call. -/
section
variable {r₀ p₀ j cap₀ : I → ℕ} {old newer : I → Mem Bool}
  {v : I → Addr} {l : I → Answer} {b₀ : I → Depot F}

theorem pay_batch (e : ∀ i, Match (z i) (z₀ i)) (t : ∀ i, Grant (m i) (z i) (x i) (N i) (H i) (D i) (U i))
    (w : ∀ i, (m i:ℝ) ≤ U i) (c : ∀ i, mapPrice (m i) (z i) (x i) ≤ U i)
    (j p₀ cap₀ : I → ℕ) (v : I → Addr) (old newer : I → Mem Bool) :
    Paid F (fun i => (((m i,j i),p₀ i,cap₀ i),(v i,old i,newer i),z₀ i,x i))
      (fun i => batch (m i) (j i) (p₀ i) (cap₀ i) (v i) (old i) (newer i) (z i) (x i)) U := by
  let a := fun i => (((m i,j i),p₀ i,cap₀ i),(v i,old i,newer i),z₀ i,x i)
  have p := Paid.input (F:=F) (a:=a) (T:=U)
  have y := (p.fst.fst.fst.pair p.snd.snd).seq (pay_stage e t w c)
  have q := p.snd.fst
  have r := (q.fst.pair (q.snd.fst.pair (q.snd.snd.pair y.fst.snd))).pair
    p.snd.snd.fst.fst.fst.fst.fst.snd.fst
  apply (p.fst.pair (r.pair (y.fst.fst.pair y.snd))).congr
  intro i
  have h : (z₀ i).1.1.1.1.2.1 = (z i).1.1.1.1.2.1 := (e i).pin.symm
  simp only [a,batch,preparedBatch,Repair.printed,h];rfl

end



variable {a₁ a₂ a₃ a₄ a₅ : I → ℕ}

theorem batch_run (e : ∀ i, Match (z i) (z₀ i)) (u : ∀ i, PaidRead (a₁ i) (a₂ i) (a₃ i) (a₄ i) (a₅ i) (z i) (x i))
    (p₀ cap₀ : I → ℕ) (v : I → Addr) (old newer : I → Mem Bool) :
    Paid F (fun i => (((a₁ i,a₂ i),p₀ i,cap₀ i),(v i,old i,newer i),z₀ i,x i))
      (fun i => batch (a₁ i) (a₂ i) (p₀ i) (cap₀ i) (v i) (old i) (newer i) (z i) (x i))
      (fun i => (charge (a₃ i) (a₄ i) (a₅ i) : ℝ)) := by
  choose j g using (fun i => (u i).grant)
  exact pay_batch e g (fun i => (u i).width) (fun i => (u i).price) _ _ _ _ _ _




end NR15.Ice
