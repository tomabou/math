import WLMI.SetupHeight.Combine

/-! # Inputs whose generated code does not need the ordinary randomized solver -/
noncomputable section
namespace WLMI.Setup
open Twin History WeightBits LV WLMI.Uniform Epilogue
variable {r n M e D : ℕ} {R : Resources} {p : Compiler} {s : Shape}

/-- Also covers tall inputs for which the reduced square is in the direct range.
This condition only mentions dimensions, never the realized outcome of a trial. -/
def Outside (R : Resources) (r n : ℕ) :=
  Domain (min r n) n → n*(min r n)^3 ≤ R.threshold (min r n) n

theorem Route.outside (hs : Route R r n s) (h : Outside R r n) (hw : WideBound R M e)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    SafeShape ((M+1+(TallBits.overhead R.q+1*24^2))*inputBits A B w^(e+10))
      s (inputValue (input A B w)) := by
  have hp : 0 < inputBits A B w := by unfold inputBits; omega
  have hb := lift_size (M:=1) (e:=2) (j:=M+1+(TallBits.overhead R.q+1*24^2))
    (f:=e+10) (by omega) (by omega) A B w
  rw [one_mul] at hb
  cases hs with
  | empty => exact safe_empty _ r n
  | easy => exact fun _ => (PivotBits.TraceCheck.certain_size A B w _).mono hb
  | trials hd ht =>
    rw [Outside,min_eq_left hd.fit] at h
    exact (ht (h hd)).elim
  | wide hr hn hv =>
    exact (safe_cutoff (a:=Reduce.trial ℚ R.q hr hn) A B w (hw hr hn hv A B w) 2).mono
      (max_le (lift_size (by omega) (by omega) A B w) hb)
  | @tall _ _ q hn ht hi =>
    rw [Outside,min_eq_right ht.le] at h
    have hd : Domain n n := ⟨hn,le_rfl,Nat.le_self_pow (by decide) _⟩
    intro ξ
    apply PivotBits.TraceCheck.OK.mono _ (lift_size (M:=TallBits.overhead R.q+1*24^2)
      (e:=4+3*2) (by omega) (by omega) A B w)
    refine TallBits.surround_complete (m:=1) (e:=2) R.q hn A B w ht.le q ξ ?_
    intro U V f
    rw [one_mul]
    exact hi.simple (.inr (.inr ⟨hd,h hd⟩)) U V f ξ

end WLMI.Setup
