import FastLDMI.Global.Marked.State

/-! # Alignment and validity after a marked update -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Distance Gliding.Numeral Tier.Panel

theorem cap_keep (h : Bounded M R X) (s : Global.Shift M X Y 0) : Bounded M R Y := by
  intro i hi
  have w := s i hi i hi
  rw [Meter.top_height M Y hi,Meter.top_height M X hi] at w
  exact w.trans (by simpa using h i hi)

theorem finish {L' : Square T I K} (m : F.mat = y.chart.mat)
    (v : Numeric.Valid A α B y) (b : Bounded M R X)
    (f : Distance.Frame (twice B) F D Z L') (p : Matched F Z.q)
    (ll : F.live = y.chart.live) (ff : F.price = y.chart.price)
    {cost : ℕ} {a : Pulse (State T I K)}
    (q : RiseStep F y.chart Z a.val.1 L' J) (r : Paid M R τ X y.chart J a cost) :
    Ready M R A α B D y a.val.1 J := by
  have s := f.grid
  rw [ll] at s
  refine ⟨v,s,q.placed m f.placed (fun _ => no_charge _),v.origin.1,v.lower.nonneg,
    q.repair.new,r.normal,?_,cap_keep b r.shift⟩
  intro i u
  rw [q.single _ rfl,← ff]
  exact p i (ll.symm ▸ u)

namespace Ready

variable (r : Ready M R A α B D y X L)
include r

theorem watch {cost : ℕ} {a : Pulse (State T I K)}
    (q : RiseStep y.chart (y.watch univ).chart X a.val.1 L J)
    (c : Paid M R τ X (y.watch univ).chart J a cost) :
    Ready M R A α B D (y.watch univ) a.val.1 J :=
  finish (F:=y.chart) (y:=y.watch univ) rfl (r.valid.watch univ) r.prepared.bound r.frame r.prepared.matched rfl rfl q c

theorem exchange (seen : Chart.Seen y.marks y.origin) (step : y.chart.Step t d A')
    {cost : ℕ} {a : Pulse (State T I K)} {H : Square T I K}
    (z : Assembled (plant y.chart) (plant (y.chart.forward A' t d 0)) (axes t d)
      X.toBed Z L H)
    (q : RiseStep (y.chart.forward A' t d 0) (y.markedPivot A' t d).chart Z a.val.1 H J)
    (c : Paid M R τ X (y.markedPivot A' t d).chart J a cost) :
    Ready M R A α B D (y.markedPivot A' t d) a.val.1 J := by
  obtain ⟨v,m⟩ := r.frame.rebuilt step r.prepared.matched z
  have h : Numeric.Valid A α B (y.markedPivot A' t d) := by
    rw [Numeric.Face.record_eq seen]
    exact (r.valid.pivot step).watch d
  exact finish (F:=y.chart.forward A' t d 0) (y:=y.markedPivot A' t d) rfl h r.prepared.bound v m rfl rfl q c

end Ready

end
end FastLDMI.Global.Marked
