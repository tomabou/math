import FastLDMI.Global.Spiral.Prior

/-! # The saved-basis source supplied to the root solver -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}


theorem overhead_calc {x t : ℕ} (p : 0 < n) (r : x ≤ 50)
    (h : t ≤ 1000*(1+D+300)*(n+1)) :
    x+2+3+1+(x+2+t+1)+1 ≤ overhead D*n := by
  unfold overhead
  have e := Nat.le_mul_of_pos_right (D+301) p
  nlinarith

theorem test_time (N i : ℕ) :
    (testSize N i).ticks = layout.time i+2+(1+1+1)+1 := by
  simp only [testSize,Dispatch.eval,Pulse.lt]

theorem prep_time (D i : ℕ) :
    (prepare D i).ticks = layout.time i+2+(Margin.setup (size i) D 300).time (size i)+1 := by
  simp only [prepare,Dispatch.eval,metric]

theorem overhead_le (d : 0 < D) (N i : ℕ) :
    (testSize N i).ticks + (prepare D i).ticks + 1 ≤ overhead D*size i := by
  have n := positive i
  have t := (layout.time_le i).trans layout_bound
  have b := (Margin.setup_run n d (by decide : 2 ≤ 300)).2
  rw [test_time,prep_time]
  change (Margin.setup (size i) D 300).time (size i) ≤ _ at b
  exact overhead_calc n t b

theorem earlier (q : Arithmetic ε) (d : 0 < D) (p : 2 ≤ A) (l : Large q D f N)
    (r : Prior (enlarged f A) K N) :
    (source q d r).Legal N (Finder.Plate.cutoff N) (pitch N) (returnRate A N) := by
  intro i s
  have z := decreases l.large s
  have h := geometry i d
  obtain ⟨j,y⟩ := form q d r i z
  have t := (meter q f d h (smaller d r i z).1 j (show 1 ≤ A by omega) z.le).trans
    (return_ok p h.size.height z.le (l.cost _ h.pos z.le))
  refine ⟨deterministic q d r i,?_⟩
  intro X alt a o u b
  obtain ⟨v,⟨k,e,g⟩,x⟩ := y.run alt a o u b
  refine ⟨v,⟨_,?_,(Nat.add_le_add (overhead_le d N i) g).trans t⟩,x⟩
  change invoke q d r i _ _ _
  rw [invoke,dif_pos (show (testSize N i).out = true from decide_eq_true z)]
  exact ⟨k,e,rfl⟩

end
end FastLDMI.Global.Spiral
