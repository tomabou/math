import NR15.Tier.PrimeEnding
import NR15.Tier.StudyTraffic
import NR53.TightRate
import NR53.TieLabFrontWeight
/-! A completed marked frame gives one exact sheet on the
original instance, including the actual marks on the real columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Close
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

abbrev parts (t : Stage F) (x : Digit.Frame F) :=
  Branched.Tight.prepare t.x x.1.1.1 (addr x) (depot x)
abbrev emit (t : Stage F) (x : Digit.Frame F) : Output F :=
  (x.1.1.1,x.2.1,(table t x).slot)

theorem exact_sheet (u : Ending t x) :
    Digit.Exact t (emit t x) := by
  obtain ⟨n,a,h⟩ := Terminal.compact (z:=depot x) (x:=x.1.2.2.1.2.1) (v:=addr x)
    u.full u.stored.sides u.stored.ordered
  rw [u.decoded.2] at h
  have e (i : Fin t.x.pairs) :
      costAt t x (i.castAdd (Phase.extra t.a)) =
      markedCost t.x.weight (t.x.decode x.2.1) i :=
    Rescan.Outer.front_marked (h:=Phase.extra t.a) t.x.weight x.2.1 i
  exact Branched.Tight.front_sheet (P:=t.x) (y:=x.1.1.1) e u.decoded.1 t.stamp.extension h u.sums

theorem range (u : Ending t x) :
    (parts t x).2.2.1 ≤ 10*t.rows+3 := by
  have a := (Level.complete u.sound).bound
  have r : Digit.height x ≤ 2*t.rows := u.stored.rows
  change (Level.directory (board (depot x))).1+1 ≤ _
  change _ ≤ 4*Digit.height x+2 at a
  omega

theorem factor (u : Ending t x) :
    (sheet t (emit t x)).cap ≤ 420*t.x.rows ∧
    (sheet t (emit t x)).span ≤ 420*t.x.pairs := by
  let q := (parts t x).2.2.1
  have v : q ≤ 10*t.rows+3 := range u
  have := t.bounds
  have := t.pos
  have := t.nonempty
  change t.x.rows+q+q+q+1 ≤ _ ∧ 2*(t.x.pairs+q)+q+1 ≤ _
  omega

end NR15.Digit.Close
