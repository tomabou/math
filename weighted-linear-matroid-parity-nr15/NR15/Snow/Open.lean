import NR15.Snow.Skin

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


theorem open_compacted (e : ∀ i, Snapshot (A i) (A' i)) (g : ∀ i, runsReady (deposit (A i))) :
    Paid F (fun i => deposit (A' i)) (fun i => compacted (deposit (A i)))
      (fun i => readerFee (unroll (deposit (A i)))) := by
  have p := fixed_unroll.paid (fun i => deposit (A' i)) (fun i => read_pos (deposit (A i)))
  have t := paid_fast.pull (fun i => Roll.layer (A' i))
  apply p.seq
  apply (t.mono _).congr
  · intro i
    rw [(same (e i)).1];exact (faithful (g i)).1
  intro i
  rw [(same (e i)).1,(same (e i)).2]; exact overall (g i)

theorem access (e : ∀ i, Snapshot (A i) (A' i)) (g : ∀ i, runsReady (deposit (A i)))
    (x : I → Tableau F) :
    Paid F (fun i => staging (A' i) (x i)) (fun i => sparseInput (staging (A i) (x i)))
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
  have l := (y.snd.snd.fst.pair k.snd.fst).seq
    ((Reduce.Peel.paid_output _).mono (fun i => (b i).2.2.2))
  have f : Paid F a' (fun i => (a i).2.1) U := by
    apply y.snd.fst.congr
    intro i
    have h : (A' i).1.1.1.1.1 = (A i).1.1.1.1.1 := (e i).dims.symm
    simp only [a,a',staging,Branched.sheet,deposit,h]
  exact (f.pair (l.pair k.snd.snd)).pair k.fst


end NR15.Snow
