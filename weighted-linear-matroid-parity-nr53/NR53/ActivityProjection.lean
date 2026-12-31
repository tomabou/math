import NR53.ActivityLook
import NR53.ActivitySupport

/-! At a simultaneous opening, a previously shortening pivot has a response in a child on the same side. If the child is not growing this forces the child to be shortening at that coordinate. -/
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

section

include w
open Stages
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

include v
theorem falling_witness (u : w.guide.stage.level i = 1) (y : w.guide.stage.pin i = i) :
    ∃ j, w.guide.stage.pin j = i ∧ w.price i = w.price j ∧ w.dye i = w.dye j ∧
      (v.guide.stage.level j ≠ 2 → v.guide.stage.pin j = j ∧ v.guide.stage.level j = 1) := by
  have d : w.guide.active i := (w.guide.falling i).mp (.inr ⟨u,y⟩)
  obtain ⟨z,l,e⟩ := w.endTime.simultaneous w.release (Skew.axis F i)
  obtain ⟨r,g,a⟩ := Opening.subset (w.peel.tight w.mid) w.reveals.parent
    (w.peel.input w.mid) l
  have m : (w.peel.tight w.mid).lift r i ≠ 0 := by rw [a,e i d];simp [Skew.axis]
  obtain ⟨j,p,q,t,k⟩ := Activity.source (i:=i) (z:=r) w.peel.shear y m
  rw [w.priced] at q
  have t' : w.dye i = w.dye j := by
    change (if w.dye i then (1:ℤ) else -1) = (if w.dye j then 1 else -1) at t
    cases b : w.dye i <;> cases f : w.dye j <;> simp_all only [↓reduceIte,Bool.false_eq_true] <;> omega
  refine ⟨j,p,q,t',fun h => ?_⟩
  have l₀ := (v.res.span r).mp g
  have f := mt (v.guide.hot j).mpr h
  have m₀ : w.peel.pin j = j := by
    by_contra e
    exact k (l₀.2 j f (.inl (Ne.symm e)))
  have d₀ : v.guide.stage.level j ≠ 0 := fun b =>
    k (l₀.2 j f (.inr ((v.guide.cold j).mp b)))
  exact ⟨(w.cold_child v h).trans m₀, by have := v.guide.stage.max j; omega⟩

end

/-! If the child keeps all the marked axes, the projection forces its next pivot to have its predecessor's color, with a price tie at the instant of release. -/
section

include w
open Stages
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

theorem cooling (l : w.guide.stage.level i ≠ 2) (s : j ∈ w.guide.stage.groupAt i)
    (d : w.price j < w.price (w.guide.stage.pin i)) :
    evalAt n x.1.1.1.2 j < evalAt n x.1.1.1.2 (w.guide.stage.pin i) := by
  have b := Stage.group_same s
  simp only [price,Guide.advance,w.guide.speed,b,w.guide.stage.common,l,
    w.guide.stage.fixed,↓reduceIte] at d
  split_ifs at d <;> simp only [mul_zero,mul_one,mul_neg,add_zero] at d <;> omega

include v
theorem cold_transfer (l : v.guide.stage.level i ≠ 2)
    (e : w.guide.stage.level i = 1)
    (k : ∀ j ∈ w.guide.stage.groupAt i, w.dye (w.guide.stage.pin i) = w.dye j →
      j ∈ v.guide.stage.groupAt i) :
    v.guide.stage.level i = 1 ∧
    w.dye (w.guide.stage.pin i) = w.dye (v.guide.stage.pin i) ∧
    w.price (w.guide.stage.pin i) = w.price (v.guide.stage.pin i) := by
  obtain ⟨j,p,m,u,y⟩ := w.falling_witness v ((w.guide.stage.common i).trans e)
    (w.guide.stage.fixed i)
  have h := k j (w.guide.stage.member.mpr p) u
  have b := Stage.group_same h
  obtain ⟨g,t⟩ := y (b ▸ l : v.guide.stage.level j ≠ 2)
  rw [← v.guide.stage.member.mp h,g]
  exact ⟨b.symm.trans t,u,m⟩

theorem changed_pin (l : v.guide.stage.level i ≠ 2)
    (e : w.guide.stage.pin i ≠ v.guide.stage.pin i) :
    w.guide.stage.level i = 1 := by
  by_cases r : w.opening (w.parts.ofAxis i)
  · exact w.shortening _ r
  exact (e ((w.reveals.keep i r).symm.trans (w.cold_child v l).symm)).elim

end

end Look

end NR53.Front
