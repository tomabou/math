import FastLDMI.Global.Raw.Witness

/-! # Every accessible command returns a certified state -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {t m i n u p k j D N U Q f α β γ x₁ x₂ : ℕ}
    {I K X Y : Type} {E : Engine t m I K X} {G : Engine t m I K Y}
    {out : X → Y} {safe : X → Prop}
    {x y z v : Node t m X} {B : HeapTree t m} {h : X} {c a : Clock}
    {w : Window} {r : Route m} {b : Bool} {o : Option ℕ}
    {P : Numeric.Mask m} {d : Fin m → ℕ} {l : Zone} {cmd : Request (Fin t) (Fin m)}


variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {cost : I → ℤ}
    {C : Dynamic.Cache t m X}

/-- Strengthen the induction on the driver with the certificates already
returned by the individual commands. This does not modify any command or
the price associated to it. -/
theorem access (w : E.Access A cost C u α) :
    (restrict E).Access A cost C u α where
  det := single w.det
  reset h a b c := by
    obtain ⟨v,p,r,j,l⟩ := w.reset (restore_norm h) a b c
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  watch h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.watch (restore_norm h) a b c d e
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  release h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.release (restore_norm h) a b
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  batch h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.batch (restore_norm h) a b c d e
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  consume h a b c := by
    obtain ⟨v,p,r,j,l⟩ := w.consume (restore_norm h) a b c
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  sizes h a b c d := by
    obtain ⟨v,p,r,j,l⟩ := w.sizes (restore_norm h) a b c d
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  prepare h a b c d e f := by
    obtain ⟨v,p,r,j,l⟩ := w.prepare (restore_norm h) a b c d e f
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  ask h a b c d := by
    obtain ⟨v,p,r,j,l⟩ := w.ask (restore h) a b c d
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  raise h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.raise (restore h) a b c d e
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  align h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.align (restore h) a b
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  individual h a b c d := by
    obtain ⟨v,p,r,j,l⟩ := w.individual (restore h) a b c d
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  advance h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.advance (restore h) a b c d e
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  maximum h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.maximum (restore h) a b
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩
  normalize h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.normalize (restore h) a b
    exact ⟨v,p,⟨r,_,j⟩,j,l⟩

end
end FastLDMI.Global.Raw
