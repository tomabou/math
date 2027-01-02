import NR15.Tier.PrimeReset
import NR15.Tier.PrimeBare
/-! Entry and exit interface for an arbitrary high phase followed by
the ordinary tail. One paid reset restores physical panels erased by
the bare projection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Close
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

open NR15.Flag

structure Arrival (F : Type) [Field F] [DecidableEq F] (σ : ℝ) where
  degree : ℕ
  delay : ℕ
  last : Stage F → Digit.Frame F
  state : ∀ t, Station.State t (last t) (span t)
  empty : ∀ t : Stage F, (t.read (last t)).live = ∅
  paid : Paced F Stage.input (fun t => Digit.bare (last t))
    (fun t => t.bill σ degree) (fun t => t.limit delay)

namespace Arrival
variable (u : Arrival F σ)

theorem cert (t : Stage F) : Ending t (u.last t) :=
  ⟨(u.state t).stored,(u.state t).prepared,(u.state t).sums,u.empty t⟩

theorem paid_record (s : 3/2 < σ) :
    Paced F Stage.input (fun t => t.record (u.last t))
      (fun t => t.bill σ (u.degree+2)) (fun t => t.limit (u.delay+1)) := by
  have p := (u.paid.mono (U:=fun t => t.bill σ (u.degree+2))
    (fun t => rate_mono t.pos le_rfl (Nat.le_add_right ..))).cap
    (P:=fun t => t.limit (u.delay+1)) (fun t =>
      Nat.pow_le_pow_right (logFactor_pos _) (Nat.le_succ _))
  exact ((Stage.pay_task (by linarith) _).paced _).pair p

def result (s : 3/2 < σ) : Result F σ where
  degree := u.degree+2
  delay := u.delay+1
  tall := Nat.succ_pos _
  last t := reset t (u.last t)
  cert t := (u.cert t).reset_ok
  small t := (u.cert t).small
  paid := (u.paid_record s).seq (reset_billed s (Nat.le_add_left ..) (Nat.succ_pos _) u.cert
    (fun t => (u.state t).small))

def certified (s : 3/2 < σ) : Tier.Study.Record ((u.result s).passes s.le) := by
  refine (u.result s).record s.le 20 (fun t => ?_)
  refine ⟨1,span t,?_,(sup t).2.2.1,le_rfl⟩
  rw [one_mul]
  exact fun i _ => ((u.cert t).pristine.short i).trans (Nat.le_add_left _ _)

include u in
theorem available (s : 3/2 < σ) :
    ∃ p : Passes F σ, Nonempty (Tier.Study.Record p) := ⟨_,⟨u.certified s⟩⟩

end Arrival
end NR15.Digit.Close
