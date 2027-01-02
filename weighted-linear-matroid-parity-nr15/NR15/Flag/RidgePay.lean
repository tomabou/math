import NR15.Flag.RidgeCode
/-! Costs for the rank computation from the thin cabinet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {I : Type*} {u : I → Cabinet F} {t : I → ℕ} (p₀ : ∀ i, Level.Sound (t i) (u i))

theorem small_log (n : ℕ) :
    Nat.log 2 n = if n < 2 then 0 else logFactor (n - 2) := by
  split
  next h => interval_cases n <;> decide
  next h => rw [logFactor,Nat.sub_add_cancel (le_of_not_gt h)]

include p₀

theorem pay_dark (a : ∀ i, Slot (u i)) :
    Paid F (fun i => (book (u i),(a i).val))
      (fun i => Nat.log 2 (volume (book (u i)) (a i).val)) (fun i => unit (u i)) := by
  let y := fun i => (book (u i),(a i).val)
  have b : Budget (fun i => unit (u i)) := fun _ => unit_budget _
  have A : Fixed F (fun z : (Book F × ℕ) × ℕ => tint z.1.1 z.1.2 z.2) := by circuit
  let s i := volume (book (u i)) (a i).val
  have e : Paid F y s (fun i => unit (u i)) :=
    (Fixed.enumerate (Level.fixed_width Fixed.var.fst.fst) A y b (fun i => unit_width (u i))).fst
  have c : Paid F y (fun i => ((s i-2:ℕ) : ℤ)) (fun i => unit (u i)) := by
    exact (e.thenFixed ((Fixed.var.dec (.num 2)).scale (.int 1)) b).congr
      (fun _ => mul_one _)
  have v (i) : (logFactor (s i - 2):ℝ) ≤ unit (u i) := by
    by_cases h : s i < 2
    · rw [Nat.sub_eq_zero_of_le h.le,show logFactor 0 = 1 by decide,Nat.cast_one]
      exact b i
    have j := small_log (s i)
    rw [ite_eq_right h] at j
    have w : s i ≤ Level.width (u i) := by
      unfold s
      rw [volume_eq (p₀ i),dark,(p₀ i).dim]
      simpa using (card_le_univ (NR15.Tier.Fold.black (u i) (Body (p₀ i) (a i))))
    rw [← j]
    exact (Nat.cast_le.mpr ((Nat.log_le_self 2 _).trans w)).trans (unit_width _)
  have q := c.seq (paid_log F (fun i => s i-2) b v)
  have g : Fixed F (fun z : ℕ × ℕ => if z.1 < 2 then 0 else z.2) := by circuit
  exact ((e.pair q).thenFixed g b).congr (fun i => (small_log _).symm)

theorem pay_levelsAt :
    Paid F (fun i => book (u i)) (fun i => levelsAt (book (u i))) (fun i => Level.rate (u i)) := by
  let f := fun i j => levels (book (u i)) j + Nat.log 2 (volume (book (u i)) j)
  apply pay_slots (z:=fun i => book (u i)) (f:=f) p₀ (.num 0)
    (Fixed.var.snd.fst.paid _ (fun _ => Level.rate_ge _))
  have a := pay_level (I:=Tick (slots u)) (t:=fun j => t j.1) (fun j => u j.1)
    (fun j => j.2) (fun j => p₀ j.1)
  have c := pay_dark (I:=Tick (slots u)) (t:=fun j => t j.1)
    (fun j => p₀ j.1) (fun j => j.2)
  refine ((a.pair c).thenFixed (show Fixed F (fun z : ℕ × ℕ => z.1+z.2) by circuit)
    (fun _ => unit_budget _)).congr ?_
  intro j
  unfold f levels
  rw [tab_in _ _ (show j.2.val < (book (u j.1)).2.1 from j.2.isLt)]

end NR15.Flag.Aux.Ridge

