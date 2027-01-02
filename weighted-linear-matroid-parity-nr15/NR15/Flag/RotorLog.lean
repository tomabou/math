import NR15.Flag.RotorStep

/-! Lift the single-stage law to the interval implementation,
both for addition and for retirement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {t n i j k l o m r s q : ℕ} {z : Meta F} {w : Mem ℕ} {live₀ : ℕ → Prop}
    {G H : Mem F} {Q : Query F} {b : Bool}
    {a : Plan F} {x : Book F} {T : ℕ → Grid F}


namespace Each
variable (u : Each a T)
include u

theorem follows (h : q < depth a.2.1) :
    Follows (physical a T) a.1.2 q (T q) (T (q+1)) := by
  intro l p i v
  let t := visit (depth a.2.1) a.1.2 q
  let j := (probes a.2.1).2 l
  dsimp only
  unfold liveNow at v
  rw [direct,ite_eq_left v]
  change T q j i + signed a.1.2 (step (physical a T) t i j) = T (q+1) j i
  rw [show step (physical a T) t i j = _ from done_at h]
  exact (u _ h _ p (T q j) (fun _ _ => rfl)).1 i v

theorem right (h : q < depth a.2.1) :
    let t := visit (depth a.2.1) a.1.2 q
    stageOK (physical a T) (a.1.1 t) a.1.2 q (T q) (T (q+1)) := by
  intro t l p M j _ g
  have v := u _ h _ p
  refine ⟨fun i d => ?_,(v M g).2⟩
  change rateAt (record a.2.1 t).1 (exponent a.2.1) (key a.2.1 t i) (a.1.1 t) M =
    step (physical a T) t i j
  rw [show step (physical a T) t i j = _ from done_at h]
  exact v.same d M g

theorem drives (b : a.2.2 = T 0) : Drives answer a (physical a T) T :=
  Journal.drives ⟨responses a.2.1,rfl⟩ b (fun _ h => u.follows h) (fun _ h => u.right h)

theorem execute (b : a.2.2 = T 0) (f : Debt.Fit a.2.1 n r)
    (l : i < (probes a.2.1).1) :
    Journal.execute a ((probes a.2.1).2 i) = T (depth a.2.1) ((probes a.2.1).2 i) := by
  obtain ⟨k,m,⟨p⟩,_⟩ := Debt.bills f 1 1
  exact (u.drives b).correct (p.filled (expected a T)) l

end Each
end NR15.Flag.Journal

