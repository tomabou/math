import NR53.RectLink
import NR53.ChargeSum

/-! A non-fused active part must contain an axis gaining a unit of
gauge. The charge uses the same shear tested by Save.record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys Phys.Bands Packing

def unitAt (i : Fin n) := w.guide.stage.gauge w.dye w.price i
def totalAt := ∑ i : Fin n, w.unitAt i

theorem total_bound : w.totalAt ≤ n*(16*x.1.1.1.1.1.2+16) := by
  have e : univ.filter (fun i => w.dye i = true) = small n x.1.1.1.1.1.2 := by
    ext i; simp [dye,side]
  have s (i : Fin n) : w.unitAt i ≤ 16*x.1.1.1.1.1.2+16 := by
    have h := Stage.gauge_le (a:=w.guide.stage) (p:=w.price) (γ:=w.dye) i
    rw [e,small_card w.state.root.data.bound] at h
    exact h
  simpa [totalAt] using sum_le_sum (s:=univ) (fun i _ => s i)

include v
theorem earns (b : Ordered n x) : v.created.card + w.totalAt ≤ v.totalAt := by
  have r : w.price = evalAt n (hopBack x).1.1.1.2 := w.priced.symm
  have earn (i) (u : v.guide.stage.level i = 2) :=
    Stage.gauge_gain (p:=w.price) (q:=v.price) w.stays (w.arrives.joins v.prefer)
      (fun j y z => by rw [r]; exact v.guide.decrease v.pos y z) u (w.link v b i)
  have gain (i) : w.unitAt i ≤ v.unitAt i := by
    by_cases h : v.guide.stage.level i = 2
    · exact (earn _ h).1
    have y := mt (w.grows v i) h
    rw [unitAt,Stage.gauge,ite_eq_right y]
    exact Nat.zero_le _
  apply Stage.pay_increments w.unitAt v.unitAt v.guide.stage.pin v.created gain
  intro i h
  obtain ⟨_,f,l,a⟩ := mem_filter.mp h
  by_contra g
  apply a
  refine ⟨(v.guide.stage.common i).trans l,?_⟩
  intro j e
  have y : v.guide.stage.pin j = v.guide.stage.pin i := congrArg Subtype.val e
  have z : v.guide.stage.level j = 2 := (Stage.group_same (v.guide.stage.member.mpr y)).trans l
  have eq := (gain j).eq_of_not_lt (fun p => g ⟨j,y.trans f,p⟩)
  obtain ⟨m,d⟩ := (earn _ z).2 eq
  refine ⟨m.trans y,?_⟩
  by_cases k : v.guide.stage.pin j = j
  · simpa only [k] using v.guide.center j
  by_contra q
  apply d k
  rw [r]
  exact v.shear_tie j q

end Look
end NR53.Front
