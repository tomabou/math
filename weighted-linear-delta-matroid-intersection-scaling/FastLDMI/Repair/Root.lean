import FastLDMI.Repair.Certified
import FastLDMI.World.Toll

/-! # The comparison at the physical root -/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K I : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {L M : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}

structure PivotAt (P Q : Input V K) (q : V → ℤ) (D : Finset V) : Prop
    extends Switch P Q D where
  regular : Reg P.mat D
  pivot : Pivot P.mat D Q.mat
  zero : cost (P.toll q) D = 0

structure Assembled (P Q : Input V K) (D : Finset V) (x : Bed V K)
    (y : Store V K) (L M : Matrix V V K) : Prop where
  overlay : Overlay Q All x y M
  copies : Copies P Q All D x y L M

namespace PivotAt
variable (a : PivotAt P Q x.q D) (u : Surface P All x L)
    (w : Assembled P Q D x y L M)
include a

theorem legal (L : Matrix V V K) : (P.reserve id x.q L).legal D :=
  fun i h => ⟨_,(a.paired i).mpr h,rfl⟩

include u

theorem attained : (P.reserve id x.q L).Attains (partOf id D) := by
  rw [partOf_id]
  apply (u.reserve_safe (Span.all V) a.old).attains (a.legal L) _ a.zero
  exact ((screen_display (u.unit (Span.all V)) (skew_sub a.old id)).test
    (screen_iso (u.unit (Span.all V)) (skew_sub a.old id)) D).mpr a.regular

include w

theorem up : Table.Up (P.reserve id x.q L) (Q.reserve id y.q M) D
    (layerMap P Q D id L M x y) (Forest Q All y M) := by
  have b := w.overlay.up a.toSwitch u w.copies (Span.all V) (a.attained u)
  rwa [partOf_id] at b

theorem filtered : Preserves y.q x.q (layerMap P Q D id L M x y) :=
  Table.pivot_down (u.reserve_safe (Span.all V) a.old) (a.legal L) a.pivot a.regular
    a.zero a.old a.new (u.unit (Span.all V)) (w.overlay.unit u w.copies (Span.all V))
    rfl (a.up u w).rel.coord (a.up u w).approx

theorem forest : Forest Q All y M := (a.up u w).finish (a.filtered u w)

theorem total : ∑ i, y.q i = ∑ i, x.q i := by
  have z := (a.up u w).rel.cap _ (a.legal L)
  rw [show D ∆ D = ∅ by simp] at z
  change 2 * cost (Q.toll y.q) ∅ - ∑ i, y.q i = 2 * cost (P.toll x.q) D - ∑ i, x.q i at z
  rw [a.zero,show cost (Q.toll y.q) ∅ = 0 from sum_empty] at z
  omega

theorem singleton {i} (b : P.mate i = i) : y.q i = flipPrice x.q D i := by
  have g := (a.up u w).rel.inv (a.filtered u w).toIso
  have k : (Q.reserve id y.q M).legal {i} := by
    intro j v
    rw [mem_singleton] at v
    exact ⟨j,by simp [v],by simp [a.mate,v,b]⟩
  have h := g.cap _ k
  change 2 * cost (P.toll x.q) ({i} ∆ D) - ∑ i, x.q i =
    2 * cost (Q.toll y.q) {i} - ∑ i, y.q i at h
  have e : cost (P.toll x.q) ({i} ∆ D) = flipPrice x.q D i := by
    rw [symmDiff_comm]
    have s := sum_change D {i} (P.toll x.q)
    change _ = cost (P.toll x.q) _ - cost (P.toll x.q) D at s
    rw [a.zero,sub_zero,sum_singleton] at s
    rw [← s]
    simp [LDMI.change,flipPrice,Input.toll,b]
  rw [e,a.total u w,cost,sum_singleton,Input.toll,a.mate,if_pos b] at h
  omega

end PivotAt
end
end FastLDMI.Arbor
