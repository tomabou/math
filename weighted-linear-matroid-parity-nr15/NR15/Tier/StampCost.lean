import NR15.Tier.Stamp

/-! Full linear-in-input charging for the table of equality names. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR15.Tier.Stream

variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

abbrev StampArg := (Grid Bool × ℕ) × ℕ × Mem ℕ

theorem paid_refine (a : I → Grid Bool) (n l : I → ℕ) (s : I → Mem ℕ)
    (p : ∀ i, 0 < n i) :
    Paid F (fun i => ((a i,n i),l i,s i)) (fun i => refineBlock (a i) (n i) (l i) (s i))
      (fun i => n i) := by
  let x := fun i => ((a i,n i),l i,s i)
  have h := Budget.of_nat p
  have q : Paid F x (fun i => mark (key (a i) (l i) (s i)) (n i)) (fun i => n i) := by
    exact paid_scan Fixed.left.snd (Fixed.num 0).empty
      (show Fixed F (fun z : (StampArg × ℕ) × Mem ℕ =>
        store z.2 (key z.1.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2) z.1.2) by circuit)
      _ h (fun _ => le_rfl)
  apply (Paid.input.pair q).seq
  exact Fixed.payTab Fixed.left.fst.snd (.num 0)
    (show Fixed F (fun z : (StampArg × Mem ℕ) × ℕ =>
      z.1.2 (key z.1.1.1.1 z.1.1.2.1 z.1.1.2.2 z.2)) by circuit)
    _ h (fun _ => le_rfl)

theorem paid_stamp (a : I → Grid Bool) (n l b : I → ℕ)
    (p : ∀ i, 0 < n i) (c : ∀ i, 0 < b i) :
    Paid F (fun i => ((a i,n i),l i,b i))
      (fun i => stamp (a i) (n i) (l i) (b i)) (fun i => (b i:ℝ)*n i) := by
  have h : Budget (fun i => (b i:ℝ)*n i) :=
    fun i => one_le_mul_of_one_le_of_one_le (Budget.of_nat c i) (Budget.of_nat p i)
  let x := fun i => ((a i,n i),l i,b i)
  let y := fun i => stamp (a i) (n i) (l i)
  apply Paid.loop (s := y) h (Budget.of_nat p) 1 (by simp) Paid.input.snd.snd
    ((Fixed.num 0).empty.paid _ h)
  have g : Fixed F (fun z : (((Grid Bool × ℕ) × ℕ × ℕ) × ℕ) × Mem ℕ =>
      (z.1.1.1,z.1.1.2.1+z.1.2,z.2)) := by circuit
  apply (g.paid _ (fun j : Tick b => Budget.of_nat p j.1)).seq
  exact paid_refine _ _ _ _ (fun j => p j.1)

theorem paid_names (a : I → Grid Bool) (n b : I → ℕ)
    (p : ∀ i, 0 < n i) (c : ∀ i, 0 < b i) :
    Paid F (fun i => ((a i,n i),b i)) (fun i => names (a i) (n i) (b i))
      (fun i => (b i:ℝ)*((b i:ℝ)*n i)) := by
  have u : Budget (fun i => (b i:ℝ)*n i) :=
    fun i => one_le_mul_of_one_le_of_one_le (Budget.of_nat c i) (Budget.of_nat p i)
  have h : Budget (fun i => (b i:ℝ)*((b i:ℝ)*n i)) :=
    fun i => one_le_mul_of_one_le_of_one_le (Budget.of_nat c i) (u i)
  apply Paid.tabulate (n := b) (f := fun i k => stamp (a i) (n i) (k*b i) (b i))
    h u 1 (by simp) Paid.input.snd ((Fixed.num 0).empty.paid _ h)
  have g : Fixed F (fun z : ((Grid Bool × ℕ) × ℕ) × ℕ =>
      (z.1.1,z.2*z.1.2,z.1.2)) := by circuit
  apply (g.paid _ (fun j : Tick b => u j.1)).seq
  exact paid_stamp _ _ _ _ (fun j => p j.1) (fun j => c j.1)

end NR15.Tier.Compare
