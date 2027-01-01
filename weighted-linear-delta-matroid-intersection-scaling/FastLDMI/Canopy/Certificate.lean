import FastLDMI.Canopy.Pull
import FastLDMI.Numeric.Entry.Correspondence

/-! # The released tables represent the completed chart -/
open Matrix
open scoped Matrix
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} (d : Slot W k) (w : Unroll.Path (plant S) U s)
  {i j : I ⊕ I} {a : Fin k} {t : ℕ}
noncomputable section
open Polar

theorem unchanged {V : Type} [Fintype V] [DecidableEq V]
    (A M : Matrix V V K) (b : Finset V) (u : IsUnit M.det)
    (e : Borderless (fun i => i ∈ b) M) :
    Reg (Table.inBasis M (-A)) b ↔ Reg A b := by
  let h := Span.subtype (fun i => i ∈ b)
  have f := e.sub_basis h u (-A)
  have z := (isUnit_nonsing_inv_det _ (e.unit h u)).ne_zero
  rw [reg_det,reg_det]
  change ((Table.inBasis M (-A)).submatrix (Subtype.val : b → V) Subtype.val).det ≠ 0 ↔
    (A.submatrix (Subtype.val : b → V) Subtype.val).det ≠ 0
  have g : (-A).submatrix (Subtype.val : b → V) (Subtype.val : b → V) =
      -(A.submatrix Subtype.val Subtype.val) := rfl
  rw [f,Table.inBasis,det_mul,det_mul,det_transpose,g,det_neg]
  simp only [ne_eq,mul_eq_zero,not_or,z,not_false_eq_true,true_and,and_true]
  simp

theorem intact (b : Finset I) :
    Borderless (fun i => i ∈ axes (∅ : Finset T) b) (w.L 0) := by
  intro x y r
  have u := (Ground.small (w.valid 0) w.bottom).part y x
  rcases u.mp ((w.valid 0).block r) with rfl|rfl
  · rfl
  rcases y with y|y|y <;> simp [plant,mate]

theorem base_regular (p : Alt S.mat) (b : Finset I) :
    Reg (transformed w 0) (axes ∅ b) ↔ Reg S.mat (axes ∅ b) :=
  unchanged _ _ _ ((w.valid 0).unit p) (intact w b)

variable [Fintype W] {w} {B : Matrix (Axes T I) (Axes T I) K}

theorem regular (v : Closed w B) (b : Finset I) :
    Reg (Cone.pull (bill d w B) (lift d w)) (b.disjSum b) ↔ Reg S.mat (axes ∅ b) := by
  rw [← base_regular w v.alt]
  have e : axes (∅ : Finset T) b = (b.disjSum b).image inr := by
    ext x; rcases x with _|(_|_) <;> simp [mem_image]
  rw [e]
  exact (reg_image inr_injective (fun i _ j _ => pulled d v i j)).symm

theorem represents {F : Numeric.Face T I K}
    {w : Unroll.Path (plant F.chart) U s} (v : Closed w B) :
    (finished d w B).Represents F :=
  ⟨v.feasible d,payment d w _,lift d w,lifted d w v.alt,regular d v⟩

end
end FastLDMI.Harvest
