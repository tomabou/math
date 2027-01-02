import NR15.Snow.Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ice


open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader
open NR53.Phys.Reader.Collect.Splitter NR53.Phys.Uncut
open NR15.Frost (Snapshot)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k : ℕ}
  {a b : Layer F} {u u' : Cabinet F} {A A' : I → Cabinet F}

open NR53.Repair.Actual.Middle NR53.Branched NR53.Branched.Restart
variable {x : I → Tableau F} {m N H D : I → ℕ} {U : I → ℝ}

open NR53.Postorder.Split.Pages.Compressed NR53.Phys.Reader.Collect.Balance

structure Match (z z' : Cabinet F) : Prop where
  dims : (Repair.printed z).1 = (Repair.printed z').1
  pin : (Repair.printed z).2.1 = (Repair.printed z').2.1
  bill : z.1.1.1.2 = z'.1.1.1.2
  dark : ∀ i, Frost.Shade (z.2 i).2.1 (z.2 i) (z'.2 i)

theorem view_of_skin (e : Snapshot u u') : Match u u' :=
  ⟨e.dims,e.pin,e.bill,fun i => ⟨(e.dark i).thin,fun j h k => (not_lt_of_ge h k).elim⟩⟩

open NR15.Snow (erase erased)
theorem sheet (e : Match u u') : erase (Collect.Rapid.stripLayer (Roll.layer u)) =
    erase (Collect.Rapid.stripLayer (Roll.layer u')) := by
  have v : u.1.1.1.1.1 = u'.1.1.1.1.1 := e.dims
  have p : u.1.1.1.1.2.1 = u'.1.1.1.1.2.1 := e.pin
  simp only [erase,Collect.Rapid.stripLayer,Roll.layer,thinData,v,p,e.bill,(e.dark _).thin]

theorem same (e : Match u u') :
    fast (Roll.layer u') = fast (Roll.layer u) ∧ initFee (Roll.layer u') = initFee (Roll.layer u) := by
  have h := sheet e
  exact ⟨by rw [← stripped_fast,← erased,← h,erased,stripped_fast],by have g := congrArg initFee h.symm;exact g⟩



theorem open_compacted (e : ∀ i, Match (A i) (A' i)) (g : ∀ i, runsReady (deposit (A i))) :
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

theorem access (e : ∀ i, Match (A i) (A' i)) (g : ∀ i, runsReady (deposit (A i)))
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



theorem pay_thin (e : ∀ i, Match (A i) (A' i))
    (a : ∀ i, Bar.Grant (m i) (A i) (x i) (N i) (H i) (D i) (U i)) :
    Paid F (fun i => (A' i,x i)) (fun i =>
      ((prior (m i) (A i) (x i)).1,NR53.Postorder.Split.Pages.Compressed.thin (operand (m i) (A i) (x i)))) U := by
  have p : Budget U := fun i => (a i).one
  have b := (fixed_staging.paid (fun i => (A' i,x i)) p).seq
    ((access e (fun i => (a i).read.ready) x).mono (fun i => (a i).load))
  apply (b.fst.snd.pair (b.thenFixed fixed_readThin p)).congr
  intro i
  rw [← (a i).read.width];rfl

theorem pay_pressed (e : ∀ i, Match (A i) (A' i))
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



end NR15.Ice
