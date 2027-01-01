import FastLDMI.Arms.TJ.Cull.Fulfill

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

def engage (o : Order I) (M : I → Symbol I K) (A _L : Finset I) (φ : I → I)
    (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I) (Q P : Script I K) :
    Measured (Reply I K) :=
  let a := max (φ tag.1) (φ tag.2)
  let b := min (φ tag.1) (φ tag.2)
  let r := parse M A φ P b 1
  let y := fulfill o M Q A J ψ U a b r.result.1 r.result.2 tag
  ⟨y.result,r.time+y.time+steps [
    .read,.read,.read,.jump,.read,.read,.read,.jump,.write,.write,
    .read,.jump,.read,.read,.read,.jump]⟩

theorem engage_spec (o : Order I) (v : Direct M) (p : Paint (view M 0) A L φ)
    (n : i ∈ A) (m : j ∈ A) (u : φ i ≠ φ j)
    (e : Arrange (color A φ (φ i)) (φ i) (color A φ (φ j)) (φ j) s a t b)
    (f : Duel M A φ L s a (M a) t b J w k P) (U : Finset I) :
    let Q := restoreBoth M A φ i j P
    let z := engage o M A L φ J (repaint φ w k) U (i,j) Q P
    Result A L φ J (repaint φ w k) U (Q.deck [] (i,j)) z.result ∧
      z.time ≤ 254*Q.size+56*Fintype.card I+65 := by
  obtain ⟨z,h,t,r⟩ := merge v p n m u e f
  obtain ⟨c,d⟩ : max (φ i) (φ j) = a ∧ min (φ i) (φ j) = b := by
    cases e with
    | keep q => exact ⟨max_eq_left q,min_eq_right q⟩
    | flip q => exact ⟨max_eq_right q.le,min_eq_left q.le⟩
  obtain ⟨g,y⟩ := fulfill_spec o M (restoreBoth M A φ i j P) A J (repaint φ w k) U
    a b k z (i,j)
  dsimp only [engage]
  rw [c,d,h.get]
  dsimp only
  rw [g]
  refine ⟨r.exact v p (denominator p t o) U (i,j),?_⟩
  change _+16 ≤ _
  have l := h.nodes
  have b := h.paid
  have q : P.size ≤ (restoreBoth M A φ i j P).size := by
    simp only [restoreBoth,Script.size];omega
  omega

end Pay

end Cull

end
end FastLDMI.Arms.TJ
