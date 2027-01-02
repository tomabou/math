import NR15.Tier.StudyInvoice
import NR15.Tier.StudySignal

/-! Direct arithmetic and linear scans for the trial column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Branched NR15.Digit NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : I → Stage F} {x : I → Digit.Frame F} {a : I → Mem F} {T : I → ℝ}

abbrev Packet (F : Type) := (Input F × Carry F) × Bare F × Mem F

theorem paid_params (b : Budget T) :
    Paid F (fun i => ((t i).input,panel (x i),a i)) (fun i => params (t i) (x i) (a i)) T :=
  (show Fixed F (fun y : Packet F =>
    ((y.1.1.pairs,y.1.1.pairs+extra y.1.2),y.2.1.1.2.2.2.2,y.2.1.1.1.1,y.2.1.2.2,y.2.1.1.2.2.1,y.2.2))
    by circuit).paid _ b

theorem fixed_dual : Fixed F (dualCell (F:=F)) := by circuit

theorem fixed_entry : Fixed F (fun x : Params F × ℕ => entry x.1 x.2) := by
  let X := Params F × ℕ
  have z : Fixed F (fun x : X => x.1.2.2.2.1 (x.2/2)) := by circuit
  have f : Fixed F (fun x : X => pivotCell x.1 (x.2/2)) :=
    (show Fixed F (fun x : X => x.1.2.2.1 (x.2/2)) by circuit).branch (z.seq fixed_dual) z
  have v : Fixed F (fun x : Chart.Cell F × X => if x.2.2 < 2*x.2.1.1.1 then
      Chart.run x.1 (x.2.1.2.2.2.2.2 (2*(x.2.2/2))) (x.2.1.2.2.2.2.2 (2*(x.2.2/2)+1))
        (decide (x.2.2%2 ≠ 0)) else 0) := by circuit
  exact ((f.seq fixed_dual).pair Fixed.var).seq v

theorem paid_request (m : I → Params F) (b : Budget T) (l : ∀ i, (↑(2*(m i).1.2:ℕ):ℝ) ≤ T i) :
    Paid F m (fun i => request (m i)) T := by
  have k : Fixed F (fun x : Params F => 2*x.1.2) := by circuit
  have j : Fixed F (fun x : Params F × ℕ => index x.1.2.1 x.2) := by circuit
  exact (Paid.input (F:=F) (a:=m) (T:=T)).snd.snd.snd.snd.fst.pair
    ((Market.pay_plant (.num 0) k (.bit true) j (show Fixed F (fun x : Params F × ℕ =>
      Terminal.name x.1.2.1 (x.2/2) (decide (x.2%2=0))) by circuit) m b l).pair
    (Market.pay_plant (.lit 0) k (.bit true) j
     fixed_entry m b l))

theorem paid_next (m : I → Params F) (b : Budget T)
    (w : ∀ i, (↑(2*(m i).1.1:ℕ):ℝ) ≤ T i)
    (l : ∀ i, (↑(2*(m i).1.2:ℕ):ℝ) ≤ T i)
    (h : ∀ i, Issued (request (m i))) (u : ∀ i, invoice (request (m i)) ≤ T i) :
    Paid F m (fun i => next (m i)) T := by
  have q := (paid_request m b l).seq ((paid_passed (fun i => request (m i)) h).mono u)
  let X := Params F × Mem F
  exact ((Paid.input (F:=F) (a:=m) (T:=T)).pair q).seq
    ((show Fixed F (fun z : X => 2*z.1.1.1) by circuit).payTab (.lit 0)
      (show Fixed F (fun v : X × ℕ => v.1.2 (index v.1.1.2.1 v.2)) by circuit) _ b w)

end NR15.Tier.Study
