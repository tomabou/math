import NR15.Snow.Statement
import NR15.Chart.Fee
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

theorem fee_mix (e : ∀ i, Snapshot (A i) (A' i)) (g : ∀ i, runsReady (deposit (A i)))
    (x : I → Tableau F) :
    Paid F (fun i => staging (A' i) (x i)) (fun i =>
      Chart.collect (Repair.printed (A i)).1.1 (slips (A i)) (x i).2)
      (fun i => openTime (staging (A i) (x i))) := by
  let a := fun i => staging (A i) (x i)
  let a' := fun i => staging (A' i) (x i)
  let U := fun i => openTime (a i)
  let N := fun i => (a i).1.1.1.1.1.1
  let Q := fun i => Reduce.pack (N i) (initialArchive (a i).1)
  let P := fun i => (a i).2.2.2
  have b := fun i => open_bounds (a i)
  have y := Paid.input (F:=F) (a:=a') (T:=U)
  have r := y.fst.seq ((open_compacted e g).mono (fun i => (b i).2.1))
  have d : Paid F a' N U := y.fst.fst.fst.fst.fst.fst.congr
    (fun i => by have h := congrArg Prod.fst (e i).dims; exact h.symm)
  have s := Reduce.Peel.paid_projection N Q P (T:=U) (fun i => (b i).1)
    (fun i => (Nat.cast_le.mpr (ticket_pack _)).trans (b i).2.2.1)
  have k := (d.pair (r.pair y.snd.snd.snd)).seq s
  exact k.snd.fst

theorem mix (e : ∀ i, Snapshot (A i) (A' i))
    (a : ∀ i, Bar.Grant (m i) (A i) (x i) (N i) (H i) (D i) (U i)) :
    Paid F (fun i => (A' i,x i)) (fun i => Chart.collect (m i) (slips (A i)) (x i).2) U := by
  have p : Budget U := fun i => (a i).one
  have b := (fixed_staging.paid (fun i => (A' i,x i)) p).seq
    ((fee_mix e (fun i => (a i).read.ready) x).mono (fun i => (a i).load))
  apply b.congr
  intro i
  rw [← (a i).read.width]

variable {d K p : I → ℕ} {v : I → Branched.Addr} {w : I → Mem Bool} {M : I → Chart.Marks F}

theorem adjust (e : ∀ i, Snapshot (A i) (A' i))
    (a : ∀ i, Bar.PaidRead (m i) (d i) (N i) (H i) (K i) (A i) (x i))
    (h : ∀ i, p i ≤ N i) (v : I → Branched.Addr) (w : I → Mem Bool) (M : I → Chart.Marks F) :
    Paid F (fun i => ((A' i,x i),p i,v i,w i,M i)) (fun i =>
      Chart.update (p i) (m i) (v i) (w i) (slips (A i)) (x i).2 (M i))
      (fun i => (Bar.charge (N i) (H i) (K i) : ℝ)) := by
  choose j g using (fun i => (a i).grant)
  have y := Paid.input (F:=F) (a:=fun i => ((A' i,x i),p i,v i,w i,M i))
    (T:=fun i => (Bar.charge (N i) (H i) (K i) : ℝ))
  have r := y.fst.seq (mix (x:=x) e g)
  exact (y.snd.fst.pair (y.snd.snd.fst.pair
    (y.snd.snd.snd.fst.pair (r.pair y.snd.snd.snd.snd)))).seq
    (Chart.paid_adjusted _ (fun i => (g i).one)
      (fun i => Nat.cast_le.mpr ((h i).trans (Bar.charged ..))))

end NR15.Snow
