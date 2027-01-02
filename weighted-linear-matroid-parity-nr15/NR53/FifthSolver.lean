import NR53.FifthDispatch
import NR53.SoloBill
import NR53.WallProcessorReady

/-! Compute the shortest distance before selecting the size. The discovery, the root scan, both comparisons and any chosen batch are all charged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary.Route.Fifth
open Finset Len NR53.Ladder.Bands
variable {F : Type} [Field F] [DecidableEq F] {x : Input F} {a : State F}
  {d r b L j u q t : ℕ} {v : Answer} {y : Fragment} {z : Cursor} {p : Builder F}
  {δ : ℝ} {I : Type*} {T : I → ℝ}

/-! One deterministic program realizes the gain-sensitive bound on an arbitrary valid chart. -/
section
open NR53.Ladder.Wall

def builder (F : Type) [Field F] [DecidableEq F] : Builder F :=
  ((Classical.choice (compiled F)).processor.cache
    (Classical.choice (HI.simulated F))).collect.generator.builder

theorem ready (F : Type) [Field F] [DecidableEq F] (h : 0 < δ) :
    (builder F).Fast δ := by
  let e := Classical.choice (compiled F)
  let c := Classical.choice (HI.simulated F)
  obtain ⟨_,a⟩ := e.bounded c δ
  exact ((a.fast h).collect.root h).builder (e.processor.cache c).collect.small h

end

end NR53.Ordinary.Route.Fifth
