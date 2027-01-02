import NR15.Flag.Cluster

/-! The interval metadata use two scans of the correction subsequence
and one scan of the inherited positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Cluster
open NR53 NR15.Run NR15.Root DNS Finset Numerical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {m n i j k : ℕ}


variable {a : ι → Marked F} {x : ι → Input F}

theorem paid_left (t : Budget T) (u : ∀ i, ((a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => left (a i)) T :=
  pay_scatter Fixed.var.snd.fst Fixed.var.snd
    (show Fixed F (fun z : Marked F × ℕ => z.1.1.2.2.1 (z.1.2.2 z.2)) by circuit)
    (show Fixed F (fun _ : Marked F => fun _ : ℕ => 0) by circuit) t u

theorem paid_right (t : Budget T) (u : ∀ i, ((a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => right (a i)) T :=
  pay_scatter Fixed.var.snd.fst Fixed.var.snd
    (show Fixed F (fun z : Marked F × ℕ => z.1.1.2.2.1
      (if z.2+1 < z.1.2.1 then z.1.2.2 (z.2+1)-1 else z.1.1.1.1-1)) by circuit)
    (show Fixed F (fun _ : Marked F => fun _ : ℕ => 0) by circuit) t u

theorem paid_marks (t : Budget T) (u : ∀ i, ((a i).2.1:ℝ) ≤ T i)
    (v : ∀ i, ((a i).1.2.1:ℝ) ≤ T i) :
    Paid F a (fun i => marks (a i)) T :=
  ((Paid.input.snd.fst.pair (paid_left t u)).pair
    (Paid.input.fst.snd.fst.pair (paid_right t u))).seq (Fill.paid_slots t u v)

theorem paid_weights {b : ι → Input F × Ratio.Row F}
    (t : Budget T) (u : ∀ i, ((b i).1.1.1:ℝ) ≤ T i) :
    Paid F b (fun i => weights (b i)) T :=
  pay_scatter Fixed.var.fst.fst.fst (Fixed.var.fst.fst.snd.snd.fst.get Fixed.var.snd)
    (show Fixed F (fun z : (Input F × Ratio.Row F) × ℕ =>
      z.1.1.2.2.2 z.2 / (z.1.2 z.2).2) by circuit)
    (show Fixed F (fun _ : Input F × Ratio.Row F => fun _ : ℕ => (0:F)) by circuit) t u

theorem paid_output (t : Budget T) (u : ∀ i, ((x i).1.1:ℝ) ≤ T i)
    (v : ∀ i, ((x i).2.1:ℝ) ≤ T i) :
    Paid F x (fun i => output (x i)) T := by
  let J := {b : (ℕ × Mem F) × ℝ // 1 ≤ b.2 ∧ (b.1.1:ℝ) ≤ b.2}
  let m := fun i : ι => (⟨((x i).1,T i), t i, u i⟩ : J)
  have p := (Ratio.pay_index (F:=F) (a:=fun b : J => b.val.1)
    (T:=fun b => b.val.2) (fun j => j.property.1) fun j => j.property.2).pull m
  have q := (Ratio.paid_table (F:=F) (a:=fun b : J => b.val.1)
    (T:=fun b => b.val.2) (fun j => j.property.1) fun j => j.property.2).pull m
  have h : Paid F x (fun i => marked (x i)) T :=
    Paid.input.pair (Paid.input.fst.seq p)
  have e : ∀ i, (((marked (x i)).2.1):ℝ) ≤ T i :=
    fun i => (Nat.cast_le.mpr size).trans (u i)
  exact h.snd.pair ((h.seq (paid_marks t e v)).pair
    (((Paid.input (a:=x)).pair ((Paid.input (a:=x)).fst.seq q)).seq (paid_weights t u)))

end NR15.Flag.Cluster
