import NR15.Flag.MixPaint
/-! Uniform computation of both padded mixed updates, optionally
transposing the source rectangles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p r : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

abbrev Input (F : Type) := (Shelf × Shelf) × (Grid F × Grid F) × Grid F
def area (a b : Shelf) (c : Bool) := (get a (!c)).1 * (get b c).1
def entry (t c : Bool) (x : Input F) : Grid F :=
  let g := if c then x.2.1.2 else x.2.1.1
  if t then Function.swap g else g
def phase (t c : Bool) (x : Input F) :=
  applyAt x.1.1 x.1.2 c (entry t c x) x.2.2
def both (t : Bool) (x : Input F) :=
  paint x.1.1 x.1.2 (entry t false x) (entry t true x) x.2.2

variable {t₀ : Bool} (z : ι → Input F) (h : Budget T)
    (w : ∀ i c, (area (z i).1.1 (z i).1.2 c : ℝ) ≤ T i)
include h w

theorem paid_phase (t c : Bool) :
    Paid F z (fun i => phase t c (z i)) T := by
  have u : Fixed F (fun p : Input F => get p.1.1 (!c)) := by cases c <;> circuit
  have v : Fixed F (fun p : Input F => get p.1.2 c) := by cases c <;> circuit
  have f : Fixed F (fun y : (Input F × ℕ) × ℕ => entry t c y.1.1 y.1.2 y.2) := by
    let p := Fixed.var (F:=F) (X:=(Input F × ℕ) × ℕ)
    cases t <;> cases c
    · exact ((p.fst.fst.snd.fst.fst.get p.fst.snd).get p.snd)
    · exact ((p.fst.fst.snd.fst.snd.get p.fst.snd).get p.snd)
    · exact ((p.fst.fst.snd.fst.fst.get p.snd).get p.fst.snd)
    exact ((p.fst.fst.snd.fst.snd.get p.snd).get p.fst.snd)
  exact Tile.paid u v f Fixed.var.snd.snd h (fun i => w i c)

theorem paid_both (t : Bool) :
    Paid F z (fun i => both t (z i)) T := by
  have b := (Fixed.var (X:=Input F) (F:=F)).paid z h
  exact (b.fst.pair (b.snd.fst.pair (paid_phase z h w t false))).seq
    (paid_phase (fun i => ((z i).1,(z i).2.1,phase t false (z i))) h (fun i c => w i c) t true)

end NR15.Flag.Aux.Mix
