import NR15.SweepScan.Engine

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

theorem fix_drive : Fixed F (drive (F:=F)) := by
  have k := Fixed.var (F:=F) (X:=Box F)
  have j := (fix_dispatch (F:=F)).fst
  have t := fix_old j j.snd.snd.snd
  have v : Fixed F (fun x : Box F => warmTest (dispatch x).1) :=
    (t.fst.snd.fst.eq (.num 0)).neg.both t.fst.snd.snd
  have f : Fixed F (fun x : Box F => forth x.2.2) := by circuit
  have d : Fixed F (fun x : Box F => delete x.2.2) := by circuit
  have l : Fixed F (fun x : Box F => (x.2.2.1,x.1.2.2.2.2 (here x.2.2 + 1),x.2.2.2.2)) :=
    by circuit
  have i : Fixed F (fun x : Box F => here x.2.2) :=
    k.snd.snd.snd.snd.get k.snd.snd.snd.fst
  exact (fix_keep k.fst.fst k.fst.snd.snd.fst i).branch f
    ((fix_eligible j).branch d (v.branch f l))

def jobCost (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (a : Desk F) (c : Window) :=
  1 + tax x h σ a (here c)

variable {X : ι → Front.Data F} {H : ι → ℕ} {P : ι → Mem ℕ} {A : ι → Desk F}
  {C : ι → Window}

theorem pay_step {initial : ι → Desk F} (q : ∀ i, At (initial i) (X i) (H i) (P i) (A i) (C i))
    (p : ∀ i, here (C i) < (X i).1.1) (l : ∀ i, (jobCost (X i) (H i) (P i) (A i) (C i):ℝ) ≤ T i) :
    Paid F (fun i => box (X i) (H i) (P i) (A i) (C i))
      (fun i => box (X i) (H i) (P i) (spent (X i) (C i).1 (here (C i)) (A i))
        (land (X i) (P i) (A i) (C i))) T := by
  have b : Budget T := fun i => le_trans (Nat.one_le_cast.mpr (Nat.le_add_right ..)) (l i)
  let d := fun i => box (X i) (H i) (P i) (A i) (C i)
  have r := (fix_dispatch.paid d b).seq (pay_visit b (fun i => (q i).valid_job (p i)) (fun i f => by
    change eligible (X i) (A i) (here (C i)) = true at f
    refine le_trans (Nat.cast_le.mpr ?_) (l i)
    rw [jobCost,tax,ite_eq_left f,amount]
    exact (Nat.le_succ _).trans (Nat.le_add_left ..)))
  have t := (fix_drive.paid d b).congr fun i => driven (q i)
  exact Paid.input.fst.pair (r.pair t)


end NR15.Rake
