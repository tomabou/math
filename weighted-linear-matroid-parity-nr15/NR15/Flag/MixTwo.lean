import NR15.Flag.MixPaint
/-! Two-sided update. A transpose only needs the local target
addresses, even when the external registry is very large. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

variable {e : Shelf} {U : Reg F N} {J : Grid F}

structure Indexed (a : Shelf) (P : Reg F N) : Prop where
  records : Records a P
  aligned : Aligned a P

def transcribe (a b : Shelf) (G H : Grid F) :=
  paint a b (Function.swap G) (Function.swap G) H

theorem Covers.copy (z : Covers B P Q G) (x : Indexed a Q) (y : Indexed b P) :
    Covers B.flip Q P (transcribe a b G H) :=
  written x.records y.records x.aligned y.aligned (z.swap false) (z.swap true)

def face (a b : Shelf) (G : Grid F) (m : Bool → Grid F) :=
  paint a b (m false) (m true) G

def correct (B : Form F N) (P Q : Reg F N) (m : Bool → Grid F) :=
  ∀ c, slice B P Q c (m c)

theorem correct.copy {m : Bool → Grid F}
    (z : correct B P Q m) (x : Indexed a P) (y : Indexed b Q) :
    Covers B P Q (face a b G m) :=
  written x.records y.records x.aligned y.aligned (z false) (z true)

theorem correct.keep {m : Bool → Grid F} (z : correct B P Q m)
    (x : Indexed a P) (y : Indexed b Q)
    (old : Covers B P U G) (side : Away U b) :
    Covers B P (U ⊔ Q) (face a b G m) :=
  (old.right_quiet side).add_right (z.copy x y)

theorem two_sided {m m' : Bool → Grid F}
    (front : correct B P R m)
    (x : Indexed a P) (y : Indexed b Q)
    (w : Indexed d R) (u : Indexed e P')
    (old : Covers B P U G) (side : Away U d)
    (stable : U ≤ P) (src : Q ≤ P)
    (dest : P' ≤ U ⊔ R)
    (back : Covers B.flip P' Q (transcribe e b (face a d G m) H) →
      correct B.flip P' R m') :
    Covers B P' P' (transcribe d e (face e d J m') (face a d G m)) := by
  have f := front.keep x w old side
  have g := back ((f.cut src dest).copy u y)
  have t : Covers B R P' (transcribe d e (face e d J m') (face a d G m)) :=
    ((g.copy (G:=J) u w).copy w u)
  exact (((f.cut stable dest).left_quiet side).add_left t).cut dest le_rfl

end NR15.Flag.Aux.Mix
