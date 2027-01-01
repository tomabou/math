import FastLDMI.Global.Marked.Location
import FastLDMI.Repair.Chart

/-! # The marked subloop invariant and its two semantic transitions -/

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

def raw (y : Numeric.Face T I K) (X : Store (Axes T I) K) (G : Square T I K) : Band T I K :=
  (display y (ordinary y X),G,y.chart.mat)

def view (y : Numeric.Face T I K) (X : Store (Axes T I) K) (L : Square T I K) :=
  raw y X (table y.chart L)

/-- The authoritative chart, its interpretation and the hidden basis are ghost data. -/
structure Ready (M R : ℕ) (A : Mat (Axes T I) K) (α : I → ℤ) (B : Numeric.Tree T W)
    (D : MatrixD (Axes T I) W) (y : Numeric.Face T I K)
    (X : Store (Axes T I) K) (L : Square T I K) : Prop where
  valid : Numeric.Valid A α B y
  grid : Grid (twice B) y.chart.live D
  placed : Placed (sites (twice B) D) (fare (twice B)) X.toBed
  prepared : Prepared M R y.chart X L

namespace Ready

theorem intro (v : Numeric.Valid A α B y) (z : Base B D y X)
    (h : Bounded M R X) (f : Forest (plant y.chart) All X L) :
    Ready M R A α B D y X L :=
  ⟨v,z.grid,z.located,v.origin.1,v.lower.nonneg,f,z.clipped,z.ordinary.sign,h⟩

variable (r : Ready M R A α B D y X L)
include r

theorem output (s : Global.Shift M Y X 0) (p : ∀ e, y.chart.tight ∅ e → e = ∅) :
    High.Output M B D Y y (view y X L) :=
  ⟨rfl,⟨⟨⟨L,r.prepared.forest⟩,r.prepared.matched⟩,r.prepared.normal,r.grid,r.placed⟩,
    ⟨L,r.prepared.forest,rfl⟩,rfl,p,s⟩

theorem frame : Distance.Frame (twice B) y.chart D X L :=
  ⟨twice_shape r.valid.shape,r.prepared.alt,r.grid,r.prepared.forest,r.placed⟩

theorem strict (h : ∀ i, (y.marks i).seen = none) :
    ∀ e, (y.watch univ).chart.tight ∅ e → e = ∅ := by
  rintro e ⟨c,k⟩
  have q := r.prepared.nonneg ∅ e c
  have g (i : I) : (y.watch univ).chart.fee i = y.chart.fee i + 4 := by
    simp [Numeric.Face.watch,Mark.fresh,h]
  simp only [Chart.gap,g,sum_empty,sub_zero,sum_add_distrib,sum_const,nsmul_eq_mul] at k q
  exact card_eq_zero.mp (by omega)

end Ready

end
end FastLDMI.Global.Marked
