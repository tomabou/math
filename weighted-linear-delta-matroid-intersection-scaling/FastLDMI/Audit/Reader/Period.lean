import FastLDMI.Audit.Reader.Public

/-! The wide period consumes the same response tables. Its total
duration is bounded by the old one, strictly because the wrapper
does not exhaust either published allowance. -/

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power BandInput Mosaic
open BandInput.Swift.Wrapper
noncomputable section
set_option synthInstance.maxSize 2600

variable {V W D K : Type} [Field K] [DecidableEq K]
  {k c t : ℕ} {d : Curve.Sizes} {bal : Curve.Balanced d}
  {u : BandInput d V W D K} {x : Tools}
  {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

def dispatch {short : d.levels*d.levels ≤ d.side} (f : Swift.Ready u (enter x bal u).value)
    (r : Swift.Wrapper.Visit (Swift.visible f) bal short (service x u)) :=
  receivedReply (enter x bal u) (Swift.Wrapper.received f r) r.tables

theorem dispatch_info (a : Covers x d k c t) (e : u.table.pending.length ≤ k)
    (f : Swift.Ready u (enter x bal u).value)
    (r : Swift.Wrapper.Visit (Swift.visible f) bal a.sparse (service x u)) :
    Period Swift.physicalReader x bal u (issue x bal u r.billed) ∧
    (dispatch f r).value = (issue x bal u r.billed).value ∧
    (dispatch f r).cost < (issue x bal u r.billed).cost ∧
    dispatch f r = issue x bal u (Swift.Wrapper.received f r) ∧
    ∃ out, Swift.Report u (enter x bal u).value.live (Swift.Wrapper.received f r) out := by
  obtain ⟨h,j,m,g⟩ := receive_report (valid a e) rfl rfl f r
  have q : dispatch f r = issue x bal u (Swift.Wrapper.received f r) := by
    rw [dispatch,m]
    rfl
  refine ⟨⟨r.billed,h,rfl⟩,?_,?_,q,g⟩
  · simp only [q,issue,j]
  simp only [q,issue,j]
  have z := receive_less f r
  omega

end
end FastLDMI.Blocking.Tree.Tier.Wide
