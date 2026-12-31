import Rank2.Forest.NumericalPhase
import Rank2.Forest.StillRun

/-! Polynomial bounds for the outer variables and for the absolute
height of a chart, independent of the number of normalizations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Upper
open Internal Space Meso Meso.Delay Code Run Circuit Loop Polynomial
variable {α : Type} {L m n p c h u w d b t : α → ℕ}
    {j : ∀ i, Design (m i) (n i) (p i)}


theorem more (hh : Poly L h) (hw : Poly L w) :
    Poly L (fun i => max (h i) (w i)) :=
  (hh.add hw).mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem dense (hm : Poly L m) (hb : Poly L b) :
    Poly L (fun i => Numerical.denseH (m i) (b i)) := by
  have hc := Poly.const L 3
  have ha := (hb.add (hm.times (hm.times hb hb) hb)).add hc
  have hr := hm.inverse ha
  have hl := (hb.add (hm.times ha (hm.times hr hb))).add hc
  have hf := ((Poly.const L 2).add (hm.times (hm.times hb hr) hb)).add hc
  have hs := (hb.add (hm.times (hm.times hb hr) ha)).add hc
  exact ((hb.add hl).add hf).add hs

theorem ceiling (hm : Poly L m) (hc : Poly L c) (hu : Poly L u) (hh : Poly L h) :
    Poly L (fun i => Loop.ceiling (m i) (c i) (u i) (h i)) := by
  have h₁ := Poly.const L 1
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have ha := (hm.add h₁).mul ((h₂.mul hc).add (Poly.const L 7))
  have hM := (Poly.const L 4).mul (h₁.add hm)
  have hd := (hu.add hh).add h₃
  have hn := (h₂.add (hM.times hh hd)).add h₃
  have ht := hM.times hd (hM.inverse hn)
  have hs := (hh.add (hM.times (hM.times hh ht) hh)).add h₃
  exact hh.add (ha.add (hu.add hs))

structure Room (L : α → ℕ) (j : ∀ i, Design (m i) (n i) (p i)) : Prop where
  side : Poly L m
  extra : Poly L (fun i => (j i).H)

namespace Room

theorem widthP (hm : Poly L m) : Poly L (fun i => width (m i)) := (Poly.const L 1).add hm

theorem right (r : Room L j) : Poly L p :=
  ((Poly.const _ 4).mul (widthP r.side)).mono fun i => (j i).right

theorem wide (r : Room L j) : Poly L (fun i => (j i).block) :=
  (widthP r.side).mono fun i => (j i).terms.bound

theorem limit (r : Room L j) : Poly L (fun i => (j i).limit) :=
  (((Poly.const L 8).mul r.side).add (Poly.const L 1)).mono fun i => (j i).cap

theorem fuel (r : Room L j) : Poly L (fun i => Rates.fuel (m i)) :=
  (((widthP r.side).add (Poly.const _ 1)).add (Poly.const _ 1)).mono fun _ =>
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.log_le_self ..) _) _

theorem ready (j : ∀ i, Design (m i) (n i) (p i)) (hm : Poly L m)
    (k : ℕ) (hk : ∀ i, (j i).H ≤ k*width (m i)) : Room L j :=
  ⟨hm,((Poly.const _ k).mul (widthP hm)).mono hk⟩

end Room
end Rank2.Forest.Epoch.Upper

