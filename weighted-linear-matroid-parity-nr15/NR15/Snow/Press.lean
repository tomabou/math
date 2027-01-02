import NR15.Snow.Open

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


theorem pay_thin (e : ∀ i, Snapshot (A i) (A' i))
    (a : ∀ i, Bar.Grant (m i) (A i) (x i) (N i) (H i) (D i) (U i)) :
    Paid F (fun i => (A' i,x i)) (fun i =>
      ((prior (m i) (A i) (x i)).1,NR53.Postorder.Split.Pages.Compressed.thin (operand (m i) (A i) (x i)))) U := by
  have p : Budget U := fun i => (a i).one
  have b := (fixed_staging.paid (fun i => (A' i,x i)) p).seq
    ((access e (fun i => (a i).read.ready) x).mono (fun i => (a i).load))
  apply (b.fst.snd.pair (b.thenFixed fixed_readThin p)).congr
  intro i
  rw [← (a i).read.width];rfl

theorem pay_pressed (e : ∀ i, Snapshot (A i) (A' i))
    (a : ∀ i, Bar.Grant (m i) (A i) (x i) (N i) (H i) (D i) (U i)) :
    Paid F (fun i => (A' i,x i)) (fun i => pressed (m i) (A i) (x i)) U := by
  have b := pay_thin e a
  have v := b.snd.pair Paid.input.fst.snd
  have y := Canvas.paid (N:=N) (H:=H) (fun i => operand (m i) (A i) (x i)) (fun _ => [])
    (fun i => Canvas.open_input (a i).read.valid)
    (fun i => (A' i).2) D (M:=fun i => Roll.depth (Roll.layer (A i)))
    (fun i => by
      obtain ⟨l,h,g⟩ := (a i).read.uses
      refine ⟨l,h,fun j => ?_⟩
      rw [← probe_thin,← ((e i).dark j.val).thin,probe_thin];exact g j)
    (fun i j t => by rw [← ((e i).dark j).depth];exact (a i).read.limit j t)
    (fun i => (a i).parts)
  exact b.fst.pair (v.seq (y.mono (fun i => (a i).bill)))

variable {d K : I → ℕ}

theorem run (e : ∀ i, Snapshot (A i) (A' i))
    (a : ∀ i, Bar.PaidRead (m i) (d i) (N i) (H i) (K i) (A i) (x i)) :
    Paid F (fun i => (A' i,x i)) (fun i => pressed (m i) (A i) (x i))
      (fun i => (Bar.charge (N i) (H i) (K i) : ℝ)) := by
  choose j g using (fun i => (a i).grant)
  exact pay_pressed e g


end NR15.Snow
