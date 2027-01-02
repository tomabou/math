import NR15.Flag.Roster

/-! Uniform code cost of the numerical representative table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Roster
open NR53 NR15.Run NR15.Root.Flag Numerical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {m n i j k : ℕ}


variable {a : ι → Sheet F} {v : ι → View F}

theorem paid_view (t : Budget T) (u : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => view (a i)) T :=
  Paid.input.pair (Fixed.enumerate Fixed.var.fst.fst
    (show Fixed F (fun z : Sheet F × ℕ => flagged z.1 z.2) by circuit) a t u)

theorem paid_mult (t : Budget T) (u : ∀ i, ((v i).2.1:ℝ) ≤ T i) :
    Paid F v (fun i => mult (v i)) T :=
  pay_scatter Fixed.var.snd.fst Fixed.var.snd
    (show Fixed F (fun z : View F × ℕ => Wires.factor z.1.1.2.1 (name z.1 z.2)) by circuit)
    (show Fixed F (fun _ : View F => fun _ : ℕ => (0:F)) by circuit) t u

theorem paid_change (t : Budget T) (u : ∀ i, ((v i).2.1:ℝ) ≤ T i) :
    Paid F v (fun i => change (v i)) T :=
  pay_scatter Fixed.var.snd.fst Fixed.var.snd
    (show Fixed F (fun z : View F × ℕ =>
      Wires.jump z.1.1.2.2 (name z.1 z.2) (name z.1 (z.2+1))) by circuit)
    (show Fixed F (fun _ : View F => fun _ : ℕ => (0:F)) by circuit) t u

theorem paid_data (t : Budget T) (u : ∀ i, ((v i).2.1:ℝ) ≤ T i) :
    Paid F v (fun i => data (v i)) T :=
  (Paid.input.snd.fst.pair (paid_change t u)).pair
    (Paid.input.fst.fst.fst.pair (Paid.input.snd.snd.pair (paid_mult t u)))

theorem paid_board (t : Budget T) (u : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => board (a i)) T := by
  have f := paid_view t u
  have d : ∀ i, (((view (a i)).2.1):ℝ) ≤ T i :=
    fun i => (Nat.cast_le.mpr (short _)).trans (u i)
  exact f.pair ((f.seq (paid_data t d)).seq (Cluster.paid_output t d u))

end NR15.Flag.Roster
