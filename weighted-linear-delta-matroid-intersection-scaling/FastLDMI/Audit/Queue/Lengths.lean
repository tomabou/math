import FastLDMI.Audit.Queue.Pairs
import FastLDMI.Execution.Headers.Copy

/-! # Array dimensions from the two cursors of a data-dependent matrix call -/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

open Pulse.Consecutive
variable {K : Type} [Field K] {a : ℕ} {δ : MM.Bank}

def panels (δ : MM.Bank) (U : Clock.Edits a K) (Q : Msg a K) :=
  Pulse.Consecutive.resume U fun e =>
    Pulse.Consecutive.resume Q fun q =>
      observe (do
        let A ← Clock.left e.view
        let R ← Clock.middle e.view
        let B ← Clock.right q.view
        let Y ← Pulse.invoke (TimeSplit.panel δ (Matrix.of R) B)
        let H ← Pulse.invoke (TimeSplit.run δ A (Matrix.of Y))
        send H)

/-- Both dimensions come from lists made earlier in this very traversal.
The matrix calls receive the returned arrays, with extents carried by their
dependent types. No prior length pass, or post-copy length lookup, is used. -/
theorem panels_exact (δ : MM.Bank) (U : Clock.Edits a K) (Q : Msg a K) :
    panels δ U Q = observe (wave δ U Q) := by
  simp only [panels,Pulse.Consecutive.resume_eq]
  rfl

def update (δ : MM.Bank) (U : Clock.Edits a K) (Q Y : Msg a K) := do
  let b ← Pulse.head Q
  Pulse.cases b (fun _ => Pulse.ref []) fun _ => do
    let L ← wave δ U Q
    addRows Y L

theorem lengths (X Y : Msg a K) (h : X.length = Y.length) :
    (addRows X Y).val.length = X.length := by
  rw [addRows_exact X Y h]
  induction X generalizing Y with
  | nil => rfl
  | cons i L ih =>
    cases Y with
    | nil => simp at h
    | cons b R =>
      have t := ih R (by simpa using h)
      rw [Clock.merge]
      simp only [Pulse.bind_val,Pulse.ref_val,Pulse.cons,List.length_cons,t]

theorem update_exact (g : δ.Good) (U : Clock.Edits a K) (Q Y : Msg a K)
    (h : Y.length = Q.length) :
    update δ U Q Y = advance δ U Q Y ∧ (update δ U Q Y).val.length = Q.length := by
  cases Q with
  | nil => exact ⟨rfl,rfl⟩
  | cons x Q =>
    have j : Y.length = (wave δ U (x::Q)).val.length := by
      rw [wave_val g _ _ (by simp),h]; simp [replies]
    exact ⟨by
      apply same
      · simp only [update,advance,Pulse.bind_val,Pulse.head,List.head?_cons,
          Pulse.cases,addRows_exact Y _ j]
      · simp only [update,advance,Pulse.bind_time,Pulse.head,List.head?_cons,
          Pulse.cases,addRows_exact Y _ j],
      (lengths _ _ j).trans h⟩

end
end FastLDMI.Audit.Queue
