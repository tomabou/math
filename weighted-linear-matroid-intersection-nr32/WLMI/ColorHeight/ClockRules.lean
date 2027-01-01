import WLMI.ColorHeight.EnvelopeOps
import WLMI.Flow.ChaseResult

/-! # Polynomiality of the elementary clock expressions -/
noncomputable section
namespace WLMI.ThreadBits.Digits.Cap
variable {f : Sample → ℕ}

theorem stretch {a d : ℕ} (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (u : Cap f) :
    Cap fun x => Gauss.stretch F (f x) := by
  apply ((const (F.rate * F.base^(a+a))).add
    ((const ((F.rate*F.base^(a+a+d))^a)).mul (u.pow d))).weaken
  intro x
  by_cases h : f x = 0
  · simp [h,Gauss.stretch]
  exact (Nat.le_self_pow ha.ne' _).trans
    ((Gauss.stretch_bound F ha (Nat.pos_of_ne_zero h)).trans (Nat.le_add_left _ _))

theorem square (S : MM.Square) (u : Cap f) :
    Cap fun x => Gauss.stretch (a:=2) (d:=1) S (f x) :=
  stretch (a:=2) (d:=1) S (by decide) u

theorem sharp (F : Flag.Tiers.Sharp) (u : Cap f) :
    Cap fun x => Gauss.stretch (a:=1000) (d:=251) F (f x) :=
  stretch (a:=1000) (d:=251) F (by decide) u

theorem chase (u : Cap f) : Cap fun x => Chase.size (f x) :=
  (u.add (u.add u)).weaken (fun _ => (Chase.size_eq _).le)

end WLMI.ThreadBits.Digits.Cap
