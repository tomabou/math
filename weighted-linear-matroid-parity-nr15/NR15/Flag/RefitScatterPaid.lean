import NR15.Flag.RefitScatter
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Front NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched NR53.Branched.Refill NR53.Branched.Rescan.Period NR53.Branched.Rounds
open NR53.Phys NR53.Phys.Bands NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR15.Root Finset
open NR53.Repair.Actual.Middle.Veil NR53.Repair.Actual.Middle.Veil.Release
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d N H M g : ℕ}
    {x : Cabinet F} {δ : ℝ} {ι : Type*}
    {n₀ d₀ N₀ H₀ M₀ g₀ : ι → ℕ} {y : ι → Cabinet F}

variable [∀ i, NeZero (n₀ i)]

set_option maxHeartbeats 700000 in
theorem paid_unrestricted (e : 0 < δ)
    (w : ∀ i, Scatter (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (g₀ i) (y i)) :
    Paid F (fun i => Uncut.thin (y i))
      (fun i => statement (n₀ i) (d₀ i) (y i)) (fun i => Release.time (N₀ i) (H₀ i) +
        Tilt.extra δ (N₀ i) (H₀ i)) := by
  let B := fun i => Release.time (N₀ i) (H₀ i)
  have p := Paid.input (F:=F) (a:=fun i => Uncut.thin (y i)) (T:=B)
  have c := fun i => (w i).source
  have b : Budget B := fun i => (w i).size.one
  have j : ∀ i, (n₀ i:ℝ) ≤ B i := fun i => (w i).size.linear
  have k := Observed.paid_trim c b (fun i => (w i).size.reader (c i)) j
    (fun i => (w i).size.packed (c i))
  have v : Paid F (fun i => Uncut.thin (y i)) (fun i => (n₀ i,d₀ i)) B :=
    p.fst.fst.fst.fst.fst.congr (fun i => (c i).size)
  let a := fun i => Observed.stack (n₀ i) (y i)
  have q := (v.fst.pair (v.snd.pair k)).seq (Observed.paid_bare n₀ d₀ a b j)
  let z := fun i => parcel (n₀ i) (d₀ i) (y i)
  let m := fun i => (Uncut.thin (y i)).2
  let l := fun i => Roll.depth (Roll.layer (y i))
  have g := fun i => (w i).verified
  have u := survey_paid_from_piles e z (fun _ => []) (fun i => (g i).valid) m l
    (fun i => (g i).uses) (fun i => (g i).bound)
  have s := survey_guide_from_piles e z (fun _ => []) (fun i => (g i).valid) m l
    (fun i => (g i).uses) (fun i => (g i).bound)
  have h := (u.fst.pair (u.snd.pair s)).mono (fun i => (w i).archive e)
  have r : ∀ i, 0 ≤ Tilt.extra δ (N₀ i) (H₀ i) := by
    intro i
    have j := (w i).cap.short e
    exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 3824)
      ((Nat.cast_nonneg _).trans j)).trans
        (mul_le_mul_of_nonneg_left (trimmed_plain ..) (by norm_num))
  have z₀ := ((q.pair p.snd).pair (k.snd.fst.pair k.snd.snd)).mono
    (fun i => le_add_of_nonneg_right (r i))
  have y₀ := z₀.fst.seq (h.mono (fun i => le_add_of_nonneg_left (zero_le_one.trans (b i))))
  exact (y₀.pair z₀.snd.fst).pair z₀.snd.snd

theorem paid_scatter (e : 0 < δ)
    (w : ∀ i, Scatter (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (g₀ i) (y i)) :
    Paid F (fun i => (Uncut.thin (y i),H₀ i,M₀ i))
      (fun i => statement (n₀ i) (d₀ i) (y i)) (fun i => bill δ (N₀ i) (H₀ i) (M₀ i)) := by
  let X := fun i => (Uncut.thin (y i),H₀ i,M₀ i)
  let B := fun i => bill δ (N₀ i) (H₀ i) (M₀ i)
  have v : Budget B := fun i => (w i).size.one.trans ((w i).local_time e)
  let b := fun i => decide (2*(M₀ i*M₀ i) ≤ H₀ i)
  have p := Paid.input (F:=F) (a:=X) (T:=B)
  have f : Fixed F (fun z : ℕ×ℕ => decide (2*(z.2*z.2) ≤ z.1)) := by circuit
  apply Paid.split (p:=b) v (p.snd.thenFixed f v)
  · let I := {i // b i = true}
    have y := paid_statement (fun i : I => (w i.val).shallow (of_decide_eq_true i.property))
    exact Paid.input.fst.seq (y.mono fun i => (w i.val).local_time e)
  let J := {i // b i ≠ true}
  have u := paid_unrestricted e (fun i : J => w i.val)
  refine Paid.input.fst.seq (u.mono fun i => ?_)
  have g : ¬ 2*(M₀ i.val*M₀ i.val) ≤ H₀ i.val := fun t => i.property (decide_eq_true t)
  exact (le_of_eq (congrArg (Release.time (N₀ i.val) (H₀ i.val) + ·) (if_neg g).symm))

end NR15.Flag.Refit
