import NR15.Flake.Whole
import NR15.Flake.Rebuild
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR15.Handoff
open NR53.Front (Cabinet)
open NR15.Chain (Answer test start unit size Send Join bottom fixed_unit fixed_test
  fixed_bottom blank pay_send pay_join Query Desk startAt Strip args after mask report dark axes
  fixed_report fixed_dark fixed_axes)
variable {F : Type} [Field F] [DecidableEq F] {δ c₀ c₁ c₂ T : ℝ}
  {x x' : Chain.Task F} {y y' y₁ y₂ : Answer F} {z z' w w' : Cabinet F}

open NR15.Frost (Snapshot Posted)

variable {a a' b b' : Desk F} {k : ℕ} {u : Chain.Strip}


open NR15.Run
open NR15.Ascent (Cursor resume)

theorem Same.walk {q r : Cursor F}
    (w : Walk (Ascent.update δ) q r T k) (e : Same q.2 a') :
    ∃ b', Walk (update δ) (q.1,a') (r.1,b') T k ∧ Same r.2 b' := by
  induction w generalizing a' with
  | nil => exact ⟨_,.nil _,e⟩
  | @cons x y z t v k u _ ih =>
    obtain ⟨m,g,p⟩ := e.whole u.2.2
    obtain ⟨b,d,s⟩ := ih p
    exact ⟨b, .cons (y:=(y.1,m)) ⟨u.1,u.2.1,g⟩ d,s⟩

theorem Same.rise {q : Cursor F} (h : Ascent.rebuild δ q b T) (e : Same q.2 a') :
    ∃ b', rebuild δ (q.1,a') b' T ∧ Same b b' := by
  obtain ⟨k,t,w,g,z,p⟩ := h
  obtain ⟨u,l,r⟩ := e.walk w
  exact ⟨u,⟨k,t,l,g,z,p⟩,r⟩


end NR15.Flake
