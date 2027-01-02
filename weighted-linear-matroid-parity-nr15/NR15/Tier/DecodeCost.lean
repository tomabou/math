import NR15.Tier.DecodeBuild
/-! Exact linear work for materializing a label with disjoint pieces. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Decode
open NR53 Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck NR15.Run
open NR15.Root.Flag (Sequence)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {p h n m k : ℕ} {J : Selection p} {K : Selection (p+h)}
  {M : Mem Stack} {a : Stack} {e : I → ℕ} {o : I → I}
  {d : I → Selection m} {X : Finset I} {w : Sequence I F} {y : OA.Output}
  {t : ℝ}

open SignedTerminal (Output)
variable {o₀ : Output} {T : Set (Selection p)} {V : Set (Selection (p+h))}

abbrev Batch := Mem Stack × Stack
def read (x : (Batch × ℕ) × Stack) : Stack × Stack :=
  (x.2,x.1.1.1 (x.1.1.2.2 x.1.2))
def Pull : Row Batch Stack := Pass (fun x => x.2.1) (fun _ => Stack.zero)
  (fun x y t => 1 ≤ t ∧ Stack.Cat (read x) y t)

theorem pay_pull : Bill F Pull :=
  pay_pass (by circuit) (by circuit)
    (pay_once Stack.bill read (by unfold read; circuit) id)

theorem pull (u : 1 ≤ t) (b : (a.1:ℝ) + (flatten M a).1 ≤ t) :
    Pull (M,a) (flatten M a) t := by
  refine ⟨u,collect M a,fun j => 1 + ((M (a.2 j)).1:ℝ),rfl,rfl,?_,?_⟩
  · intro i _
    have z : 1 ≤ 1 + ((M (a.2 i)).1:ℝ) :=
      le_add_of_nonneg_right (by positivity)
    exact ⟨z,z,rfl,z,le_add_of_nonneg_left zero_le_one⟩
  simpa [sum_add_distrib,flatten,collect_len] using b

abbrev Trial := (ℕ × Output) × Batch
def TrialCost : Row Trial Output :=
  fun x y t => 1 ≤ t ∧ (x.2.2.1:ℝ) + (flatten x.2.1 x.2.2).1 ≤ t ∧
    y = keep x.1.1 x.1.2 (flatten x.2.1 x.2.2)

theorem pay_trial : Bill F TrialCost := by
  apply Bill.uniform
  intro J x y t h
  have u : Budget t := fun i => (h i).1
  let f := fun x : Trial => (x.1.1,x.1.2,flatten x.2.1 x.2.2)
  have p : Paid F x (fun i => flatten (x i).2.1 (x i).2.2) t :=
    (Fixed.var.snd.paid x u).seq (pay_pull.paid fun i => pull (u i) (h i).2.1)
  have w : Paid F x (fun i => f (x i)) t :=
    (Fixed.var.fst.fst.paid x u).pair ((Fixed.var.fst.snd.paid x u).pair p)
  let g := fun z : ((ℕ × Output × Stack) × ℕ) × Bool =>
    z.2 && decide (z.1.1.2.2.2 z.1.2 < z.1.1.1)
  have q : Paid F x (fun i => check (f (x i)).1 (f (x i)).2.2 (f (x i)).2.2.1) t := by
    apply w.seq
    refine payScan Fixed.var.snd.snd.fst (show Fixed F (fun _ : ℕ × Output × Stack => true)
      by circuit) (show Fixed F g by unfold g; circuit) u ?_
    exact fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (h i).2.1
  let d := fun z : (ℕ × Output × Stack) × Bool =>
    if (decide (0 < z.1.2.2.1) && z.2) then push z.1.2.1 z.1.2.2 else z.1.2.1
  exact ((w.pair q).thenFixed (show Fixed F d by unfold d; circuit) u).congr
    (fun i => (h i).2.2.symm)

end NR15.Tier.Study.Decode
