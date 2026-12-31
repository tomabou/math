import Rank2.Internal.Panel

/-! Search for a violation of the triangle rule using the labelled
Boolean product. The same routine covers both orientations of
the unequal blocks and all four entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

abbrev Part := Bool × Bool × Fin 2 × Fin 2

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j t v : Fin m} {u : Bool}
    {L : Library d m} {H : Polynomial ℕ}

def east (W : Cells m K) (V : Set (Fin m)) (u : Bool) (i t : Fin m) :=
  i ∈ V ∧ t ∈ V ∧ Color W (!u) i t
def south (W : Cells m K) (V : Set (Fin m)) (u : Bool) (t j : Fin m) :=
  j ∈ V ∧ ¬ Color W u j t

def value (W : Cells m K) (e : Part) (i t : Fin m) :=
  let M := if e.2.1 then W i t else W t i
  M e.2.2.1 e.2.2.2

def clash (W : Cells m K) (V : Set (Fin m)) (e : Part) : Test m :=
  mismatch (east W V e.1) (south W V e.1) (Color W e.1)
    (value W e) (flip (value W e))

def Clash (W : Cells m K) (V : Set (Fin m)) (i t j : Fin m) :=
  i ∈ V ∧ j ∈ V ∧ t ∈ V ∧ ∃ u, Wedge W u i j t

omit [DecidableEq K] in
theorem clash_iff (W : Cells m K) (V : Set (Fin m)) (i t j : Fin m) :
    Clash W V i t j ↔ ∃ e, clash W V e i t j := by
  constructor
  · rintro ⟨hi,hj,ht,u,h₁,h₂,h₃,h₄⟩
    by_contra! hn
    have he (a : Bool) (p q : Fin 2) :
        value W (u,a,p,q) i t = value W (u,a,p,q) j t := by
      by_contra hh
      exact hn (u,a,p,q) ⟨⟨⟨hi,ht,h₂⟩,⟨hj,h₃⟩,h₁⟩,hh⟩
    exact h₄ ⟨Matrix.ext (he true),Matrix.ext (he false)⟩
  · rintro ⟨e,⟨⟨hi,ht,h₂⟩,⟨hj,h₃⟩,h₁⟩,he⟩
    refine ⟨hi,hj,ht,e.1,h₁,h₂,h₃,fun hh => he ?_⟩
    change value W e i t = value W e j t
    rw [value,value,hh.1,hh.2]

omit [DecidableEq K] in
theorem paint (hs : Sound W V) (hc : ∀ i t j, ¬Clash W V i t j) : Paint W V :=
  ⟨hs,fun i hi j hj t ht u he => hc i t j ⟨hi,hj,ht,u,he⟩⟩

def eastF (P : Code D (Data d m)) (u : Bool) (i t : Fin m) :=
  both (there P i) (both (there P t) (color P (!u) i t))
def southF (P : Code D (Data d m)) (u : Bool) (t j : Fin m) :=
  both (there P j) (opposite (color P u j t))

def valueF (P : Code D (Data d m)) (e : Part) (i t : Fin m) :=
  let M := if e.2.1 then reader P (.addr i) (.addr t) else reader P (.addr t) (.addr i)
  M.get e.2.2.1 e.2.2.2

def clashF (P : Code D (Data d m)) (o : Fin m) (L : Library d m) (e : Part) :=
  Scout.probe o L (eastF P e.1) (southF P e.1) (color P e.1)
    (P.seq .fst) (valueF P e) (flip (valueF P e))

def scan (P : Code D (Data d m)) (o : Fin m) (L : Library d m) :=
  multiple o (clashF P o L)

def scanW (m w : ℕ) := multipleW (Fintype.card Part) (Scout.probeW m time w)
def scanH (m b h : ℕ) (H : Polynomial ℕ) := Scout.probeH m b (peak h) H

namespace View
variable (hv : View g b h P X z V v W)
include hv

theorem east_ok (u : Bool) :
    Scout.Rules g (eastF P u) X (east W V u) time (peak h) :=
  fun i t => ((hv.at_ok i).both ((hv.at_ok t).both (hv.color_ok (!u) i t))).weaken
    (by unfold time; omega) (by unfold peak; omega)

theorem south_ok (u : Bool) :
    Scout.Rules g (southF P u) X (south W V u) time (peak h) :=
  fun t j => ((hv.at_ok j).both (hv.color_ok u j t).opposite).weaken
    (by unfold time; omega) (by unfold peak; omega)

theorem hue_ok (u : Bool) :
    Scout.Rules g (color P u) X (Color W u) time (peak h) :=
  fun i j => (hv.color_ok u i j).weaken (by unfold time; omega) (le_max_right ..)

theorem value_ok (e : Part) :
    Scout.Charges g (valueF P e) X (value W e) time (peak h) := by
  intro i t
  have hh (a b : Fin m) := (hv.reads (at_const g X a) (at_const g X b)).cell e.2.2.1 e.2.2.2
  have he : h ≤ peak h := (le_max_left ..).trans (le_max_right ..)
  simp only [valueF,value]
  split
  · exact (hh i t).weaken (by unfold time; omega) he
  · exact (hh t i).weaken (by unfold time; omega) he

theorem clash_ok (o : Fin m) (hl : BoolMM.Correct L w H) (e : Part) :
    Yields g (clashF P o L e) X (Found (clash W V e))
      (Scout.probeW m time w) (scanH m b h H) :=
  Scout.probe_ok o hl (hv.east_ok _) (hv.south_ok _) (hv.hue_ok _) hv.grid hv.alphabet
    (hv.value_ok e) (fun t j => hv.value_ok e j t) (fun _ _ _ => Iff.rfl)

theorem scan_ok (o : Fin m) (hl : BoolMM.Correct L w H) :
    Yields g (scan P o L) X (Found (Clash W V)) (scanW m w) (scanH m b h H) :=
  multiple_ok o (hv.clash_ok o hl) (clash_iff W V)

end View
end Rank2.Internal.Star.Panel
