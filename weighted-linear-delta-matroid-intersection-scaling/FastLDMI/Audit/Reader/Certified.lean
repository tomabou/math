import FastLDMI.Audit.Reader.Period

/-! Full semantic, storage and expenditure guarantees for the lower
wrapper clock. -/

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

theorem dispatch_certified (v : Archive.Arrival m₀ c₀ u)
    (g : Archive.Ready m₀ bal c₀)
    (a : Covers x d k c t) (l : d.capacity*k*d.bulk ≤ c*d.trail)
    (e : u.table.pending.length ≤ k) (b : Wall.height m₀.cache 0) :
    let f := (admitted v g a e b).ready a
    ∃! r : Swift.Wrapper.Visit (Swift.visible f) bal a.sparse (service x u),
      Period Swift.physicalReader x bal u (issue x bal u r.billed) ∧
      (dispatch f r).value = (issue x bal u r.billed).value ∧
      (dispatch f r).cost < (issue x bal u r.billed).cost ∧
      ∃ out, Certified x bal c t u (Archive.current u) (dispatch f r) out := by
  let o := admitted v g a e b
  let f := o.ready a
  obtain ⟨p,i,_⟩ := Swift.physicalReader_ok.complete bal a.sparse f
  obtain ⟨r,_,_⟩ := Swift.Wrapper.prepared (valid a e) rfl rfl bal a.sparse f i
  obtain ⟨prev,j,w,q,t⟩ := dispatch_info a e f r
  refine ⟨r,⟨prev,j,w,?_⟩,fun r' _ => r'.unique r⟩
  have l₀ : (enter x bal u).value.live = Archive.current u := by rw [o.entered a]; rfl
  rw [l₀] at t
  obtain ⟨out,h⟩ := t
  have y := (o.activation a).2
  change ∃ out, Certified x bal c _ u (Archive.current u) (dispatch f r) out
  rw [q]
  refine ⟨out,h.ordered,h.solved,⟨_,h,rfl,received a e h⟩,
    h.choice,h.colors,?_,?_,?_,expense a o.toFeed l h,?_⟩
  all_goals simp only [issue,o.entered a,initial]
  · exact y.1
  exact y.2

end
end FastLDMI.Blocking.Tree.Tier.Wide
