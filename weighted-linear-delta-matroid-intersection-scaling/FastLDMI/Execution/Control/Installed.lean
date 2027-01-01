import FastLDMI.Execution.Control.Dispatch
import FastLDMI.Execution.Control.Preparation
import FastLDMI.Global.Raw.Controller

/-! Specialization to the actual page controller, with the setup settings computed at this input dimension. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Global Numeric.Dispatch Numeric.Dynamic.Margin Reduction.Physical
set_option synthInstance.maxSize 2300
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

theorem with_settings (P : Program) {K : Type} [Field K] [DecidableEq K] {s : Settings}
    (h : Chosen (size i) P.degree 300 s) (e : Equipment (Global.rows i) i K) :
    let E := Raw.machine (P.controller (shape i h) s e)
    ∀ a b c, ZoneControls E a b c := by
  let E := Raw.machine (P.controller (shape i h) s e)
  exact dispatch_safe (E:=E) (s:=s) (D:=P.degree) h rfl h.cut.symm (shape i h).terms

theorem installed (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    let E := (P.pages K n x y).engine
    ∀ a b c, ZoneControls E a b c := by
  let i := labels n x y
  let s := (prepareDims P.degree n x y).out
  have h := preparation_chosen P.positive n x y
  rw [(preparation_exact P.degree n x y).1] at h
  let e := P.equipment K (Global.rows i) i (size i) s.2.1 _ (shape i h)
  exact with_settings P h e

end FastLDMI.Steps.Arithmetic
