import NR15.Root.HighInvoice
import NR15.Flag.Meter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]

variable {t : Stage F} {x : Digit.Frame F} {G : Parts t x} {f : Fin (width t x) → ℕ}
    {s : Search.Labels} {K : Grid F} {p : Mouth.Scale}
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read x))
local notation "A" => t.array.matrix

variable {δ : ℝ} {v : RankedGrid F}

theorem shape (t : Stage F) : Station.Shape t (h₀ t) (Study.span t) (h₀ t) := by
  have u := h₀_upper t
  rw [pow_two] at u
  exact ⟨by rw [← pow_two];exact h₀_lower t,by unfold Study.span; omega,
    Nat.le_mul_of_pos_left _ (h₀_pos t),le_rfl⟩

theorem slots (t : Stage F) (x : Digit.Frame F) : 0 < window t x ∧ window t x ≤ h₀ t := by
  have := h₀_pos t
  unfold window;split <;> omega

theorem consent (a : Consent.Active t x) (b : Window.Stored (warehouse x) v.1)
    (u : ∀ i, Window.Preferred (warehouse x) v.2 i) :
    Consent.Board t x (window t x) (duration t x) v := by
  obtain ⟨_,_,c⟩ := a.sites
  exact ⟨a,(slots t x).1,positive c,b,u _⟩

theorem launch (a : Consent.Board t x (window t x) (duration t x) v)
    {b : ℕ} (e : 0 < b) :
    Motion.Launch (task t x s p) b v := by
  obtain ⟨_,_,c⟩ := a.toActive.sites
  refine ⟨⟨_,_,_,_,_,fits c⟩,a.sums,e,a.time,a.grid,Consent.preferred_shorten a.order ?_⟩
  change 2*duration t x ≤ _
  omega

theorem bill (z : quick t x = true) :
    Motion.bill δ (task t x s p) (window t x) ≤ fee δ t x := by
  have m : 2*duration t x ≤ 4*1+2 := by simp [duration,z]
  exact ((moveTime_mono δ (Window.height (Consent.job t x) (window t x))
    (Window.columns (Consent.job t x) (window t x)) (window t x) m).trans
    (le_add_of_nonneg_left ((readyWork id).budget.nonneg (Consent.job t x)))).trans invoice

theorem fee_le (a : Consent.Board t x (window t x) (duration t x) v) (d : 0 < δ) :
    fee δ t x ≤ Station.rate δ (h₀ t) (Study.span t) (window t x) := by
  let h := h₀ t
  let n := Study.span t
  let b := window t x
  have l := shape t
  have u := slots t x
  have j : Digit.width x ≤ 2*(t.pairs+t.rows) := a.stored.span
  have p : 1 ≤ b*b := Nat.mul_pos u.1 u.1
  have y : Consent.invoice δ t x b 1 ≤ Consent.charge δ h n b := by
    have e : b ≤ 2*h := u.2.trans (by omega)
    have m : Consent.Board t x b 1 v :=
      ⟨a.toActive,u.1,Nat.one_pos,a.grid,Consent.preferred_shorten a.order (by have := a.time;omega)⟩
    exact m.cost_bound l.rank l.span e p d
  apply (mul_le_mul_of_nonneg_right y (by positivity)).trans
  have g₁ : logFactor (2*Digit.width x) ≤ logFactor (200*n) := logFactor_mono (by unfold n Study.span; omega)
  have g₂ : logFactor (90*n) ≤ logFactor (200*n) := logFactor_mono (by omega)
  unfold Consent.charge Station.rate
  rw [mul_assoc,show (32*logFactor (2*Digit.width x):ℝ) = ((32*logFactor (2*Digit.width x):ℕ):ℝ) by push_cast;rfl,← Nat.cast_mul]
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) (by gcongr; norm_num) d.le) _
    (by positivity) (by positivity)
  apply Nat.cast_le.mpr
  have r := logFactor_pos (200*n)
  calc
    _ ≤ 60000*(h*h)*n*b*logFactor (200*n)^3*(32*logFactor (200*n)) := by gcongr
    _ = (60000*32)*(h*h)*n*b*logFactor (200*n)^4 := by ring
    _ ≤ _ := by gcongr <;> omega

end Glide
end NR15.Root.High
