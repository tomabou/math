import NR15.Balance.Shift

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}


namespace Alight

theorem work_credit (z : Firm c D') (v : Legal (keep c mask) D')
    (g : Complete c D' (mask,w')) (u₁ : upper c D' w) (i₀ : i ∈ sites c) :
    weight Q c D' w i +
      (if 0 < tip c D' i then credit Q (keep c mask) D' i else 0) ≤
      cutoff c w i + (2*Q+1) + 1 := by
  have a₁ := sites_col i₀
  by_cases u : 0 < tip c D' i
  · have j : i ∈ sites (keep c mask) := by
      rw [z.remaining g.live];exact mem_filter.mpr ⟨i₀,u⟩
    have x := sites_col j
    have e : tip (keep c mask) D' i = tip c D' i :=
      (v.record (fun _ p₀ => g.row p₀) _ x).symm.trans (g.tip i a₁)
    have f : countAt (keep c mask) (tip c D' i) (ink c i) ≤
        countAt c (tip c D' i) (ink c i) :=
      count_sub (fun _ h => g.live.mem h) (fun _ _ => rfl)
    have r := (value_iff u₁ a₁).mpr ((tip_iff a₁).mp u)
    rw [weight,Sponsor.real,ite_eq_right r.ne',ite_eq_left u,credit,e,
      show ink (keep c mask) i = ink c i from rfl,value,ite_eq_right u.ne']
    have l : countAt c (tip c D' i) (ink c i) ≤ cutoff c w i := count_mono (u₁ i a₁).1
    omega
  have e : tip c D' i = 0 := by omega
  simp [e,weight,Sponsor.real,value,Alight.length,credit]

theorem debt (v : Moves b D c D' x y P E B Y) (l : Legal b D)
    (c₀ : Fit N Q c) (g : Tips b D w) (a₁ : Swapped c E mask)
    (h₁ : i ∈ sites c) :
    cutoff c (ceiling c mask w) i + (2*Q+1) ≤
      credit Q b D (chief b i) + (if i ∈ E then N else 0) := by
  have a₂ := sites_col h₁
  have y₀ := v.tr a₂
  obtain ⟨m₀,n₀⟩ := l.firm.copies ((origin b).mem _ y₀) y₀ (chief_family y₀)
  rw [credit,m₀,n₀]
  by_cases e : i ∈ E
  · have f : cutoff c (ceiling c mask w) i ≤ N :=
      (count_bound ..).trans ((panel_width ..).trans c₀.bound)
    rw [ite_eq_left e];omega
  have t : ceiling c mask w i ≤ tip b D i := by
    rw [ceiling,tab_in _ _ (row.mp (Gate.sub _ a₂)).1,ite_eq_right (mt (a₁ _ a₂).mp e),
      g i y₀];exact min_le_right ..
  rw [ite_eq_right e,add_zero,cutoff,v.input i a₂ e]
  exact Nat.add_le_add_right ((count_sub (fun _ v₀ => v.mem v₀) v.output).trans (count_mono t)) _

theorem settlement (v : Moves b D c D' x y P E B Y) (l : Legal b D)
    (c₀ : Fit (baseN f₀) (baseQ f₀) c) (g : Tips b D w) (a₁ : Swapped c E mask)
    (z : Complete c D' q₀) :
    work f₀ c D' (ceiling c mask w) (sites c) + bank (baseQ f₀) (keep c q₀.1) D' ≤
    bank (baseQ f₀) b D + (P ∩ cols b).card * baseN f₀ + baseN f₀ := by
  have q := v.ok z.live
  have h := v.upper_bound l g a₁
  rw [work,bank,v.firm.remaining z.live,sum_filter,← sum_add_distrib]
  refine le_trans (sum_le_sum fun i hi => (work_credit v.firm q z h hi).trans
    (Nat.add_le_add_right (debt v l c₀ g a₁ hi) _)) ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    show (sites c).filter (fun i => i ∈ E) = sites c ∩ E by ext; simp,sum_const,
    smul_eq_mul,mul_one]
  exact Nat.add_le_add (Nat.add_le_add (v.previous _) (Nat.mul_le_mul_right _ v.switched_count))
    (sites_le c₀)
end Alight


end NR15.Gate
