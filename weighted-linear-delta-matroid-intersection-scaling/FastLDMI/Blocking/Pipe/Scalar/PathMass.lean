import FastLDMI.Blocking.Pipe.Scalar.FinalSupport

/-! Local storage on the inspection path can increase by at most two plan constructors per transcript stroke. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

theorem attach_due (a b e : X) (u : PathLog.Outcome I X K) :
    due (PathLog.attach a b e u).2 = due u.2 := by
  unfold PathLog.attach
  split <;> simp_all

theorem rise_due (L : Finset I) (ord : I → X) (i : I) (u : PathLog.Outcome I X K) :
    due (PathLog.rise L ord i u).2 ≤ due u.2 + 2 := by
  cases u with
  | mk m p => cases p <;> simp [PathLog.rise,due,words] <;> omega

theorem path_mass (L : Finset I) (ord : I → X) (p : PathLog I X K) (m : Memo X I K) :
    due (p.eval L ord m).2 ≤ mass p.answers + 2*p.strokes.length := by
  induction p generalizing m with
  | leaf e r => cases r <;> simp [PathLog.eval,PathLog.answers,debt,PathLog.strokes,due,planOf]
  | cut e i a d ih =>
    have h := rise_due L ord i (d.eval L ord m)
    have y := ih m
    simp only [PathLog.eval,PathLog.answers,PathLog.strokes,List.length_cons]
    omega
  | resume e i a d n _ jh =>
    let u := d.eval L ord m
    have y := jh (u.1.link a e (u.1.hold e))
    simp only [PathLog.eval,PathLog.answers,PathLog.strokes,List.length_cons,List.length_append,
      mass_append]
    dsimp only [u] at y
    omega

theorem wrap_due (m : Memo X I K) (L : Finset I) (a : X) (x : I → K)
    (p : Option (Plan I K)) : due (wrap m L a x p) ≤ due p + 1 := by
  cases p <;> simp [wrap,due,words] <;> omega

theorem relay_mass (L : Finset I) (ord : I → X) (a b i j : X)
    (p : PathLog I X K) (m : Memo X I K) :
    due (p.relay L ord a b i j m).2 ≤ mass p.answers + 2*p.strokes.length+2 := by
  let y := p.submit L ord i j m
  have h := wrap_due y.1 L a (y.1.val a) y.2
  have z := wrap_due y.1 L b (y.1.val b) (wrap y.1 L a (y.1.val a) y.2)
  have q : due y.2 ≤ mass p.answers + 2*p.strokes.length := by
    dsimp only [y,PathLog.submit]
    rw [attach_due]
    exact path_mass L ord p m
  simp only [PathLog.relay]
  dsimp only [y] at q h z
  omega

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
