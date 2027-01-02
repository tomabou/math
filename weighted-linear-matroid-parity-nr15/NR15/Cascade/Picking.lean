import NR15.Delta.Select
import NR15.Snow.Mix
import NR15.Snow.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Snow


open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader
open NR53.Phys.Reader.Collect.Splitter NR53.Phys.Uncut
open NR15.Frost (Snapshot)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k : ℕ}
  {a b : Layer F} {u u' : Cabinet F} {A A' : I → Cabinet F}

open NR53.Repair.Actual.Middle NR53.Branched NR53.Branched.Restart
variable {x : I → Tableau F} {m N H D : I → ℕ} {U : I → ℝ}

open NR53.Postorder.Split.Pages.Compressed NR53.Phys.Reader.Collect.Balance

variable {d K : I → ℕ}


theorem pay_tags (e : ∀ i, Snapshot (A i) (A' i))
    (a : ∀ i, Bar.PaidRead (m i) (d i) (N i) (H i) (K i) (A i)
      (settleTable (m i) (A i) (x i))) :
    Paid F (fun i => ((m i,A' i),x i))
      (fun i => Bar.picking (m i) (A i) (settleTable (m i) (A i) (x i)))
      (fun i => (Bar.charge (N i) (H i) (K i) : ℝ)) := by
  choose D v using fun i => (a i).grant
  have b : Budget (fun i => (Bar.charge (N i) (H i) (K i):ℝ)) := fun i => (v i).one
  have h := paid_settled A' x b (fun i => (a i).width)
  have p := h.congr (fun i => show (A' i,settleTable (m i) (A' i) (x i)) =
    (A' i,settleTable (m i) (A i) (x i)) from Prod.ext rfl (Prod.ext rfl (prices (e i) _)))
  have r := p.seq (mix e v)
  exact (Paid.input.fst.fst.pair r).seq (Bar.pay_bounded b (fun i => (a i).width))


end NR15.Snow
