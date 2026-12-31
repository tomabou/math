import NR53.ProjectPlace
import NR53.RelayLength
import NR53.RelayFire

/-! Old active locations with equal combined price at the new instant are returned together, even if the queried entries vanished in the pre-opening table. -/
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

section

include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}

def Output (u : Alarm.Plan) (x : Cabinet F) (d : Alarm.Record) :=
  shape u (armed x) ∧ ∀ j i, (∃ b, listed d (directed b j i)) ↔
    Touch u (frontPrice (armed x)) (frontSpeed (armed x)) (elapsed x) j i

omit w in
theorem touching {a : Drive F} {t j i : ℕ} (l : j < rows u) (r : i < Alarm.cols u)
    (p : 0 < t) (h : frontSpeed a true j = -1) (e : frontSpeed a false i = -1)
    (g : flow (frontPrice a) (frontSpeed a) t true j +
      flow (frontPrice a) (frontSpeed a) t false i = 0) :
    Touch u (frontPrice a) (frontSpeed a) t j i := by
  refine ⟨l,r,?_,by omega,g⟩
  simp only [flow,move,h,e,mul_neg,mul_one] at g
  omega

theorem at_column (s : shape u (armed x)) (j : Fin n) :
    j.val < Alarm.cols u ∧
    flow (frontPrice (armed x)) (frontSpeed (armed x)) (elapsed x) false j.val = w.price j ∧
    frontSpeed (armed x) false j.val = w.guide.velocity j := by
  have l := j.isLt.trans_eq (s.2.trans w.state.root.data.length).symm
  have d : frontSpeed (armed x) false j.val = w.guide.velocity j := w.view.speed j
  exact ⟨l,by rw [flow,move,d];rfl,d⟩

theorem at_row (s : shape u (armed x)) (l : w.dye j = true) :
    j.val < rows u ∧
    flow (frontPrice (armed x)) (frontSpeed (armed x)) (elapsed x) true j.val = w.price j ∧
    frontSpeed (armed x) true j.val = w.guide.velocity j := by
  have b : j.val < (armed x).1.1.1.2 := small_mem.mp (of_decide_eq_true l)
  have d : frontSpeed (armed x) true j.val = w.guide.velocity j := by
    simp only [frontSpeed,b.ne,and_false,↓reduceIte]
    exact w.view.speed j
  refine ⟨(Nat.lt_succ_of_lt b).trans_eq s.1.symm,?_,d⟩
  rw [flow,move,d,frontPrice,ite_eq_right (fun t => b.ne t.2)]
  rfl

theorem at_base (s : shape u (armed x)) :
    x.1.1.1.1.1.2 < rows u ∧
    flow (frontPrice (armed x)) (frontSpeed (armed x)) (elapsed x) true x.1.1.1.1.1.2 =
      x.1.1.2.1 - (elapsed x:ℤ) ∧ frontSpeed (armed x) true x.1.1.1.1.1.2 = -1 := by
  rw [s.1]
  simp [flow,move,frontPrice,frontSpeed,armed,sub_eq_add_neg]

theorem stamp (s : Output u x d) (l : w.dye j = true)
    (a : w.guide.active j) (b : w.guide.active i) (q : w.price j + w.price i = 0) :
    ∃ r, listed d (directed r j.val i.val) := by
  obtain ⟨g,h,t⟩ := w.at_row s.1 l
  obtain ⟨k,m,f⟩ := w.at_column s.1 i
  exact (s.2 _ _).mpr (touching g k w.pos (t.trans ((w.guide.falls j).mpr a))
    (f.trans ((w.guide.falls i).mpr b)) (by rw [h,m,q]))

end

/-! P.24 coverage after an arbitrary correction. The numerical values used for deciding the stop play no role in this coverage theorem. Only the recorded physical locations are needed. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}

def named (d : Alarm.Record) (j i : ℕ) := ∃ b, listed d (directed b j i)

theorem Placed.named_source (s : Output u x d) (l : w.Placed i z)
    (h : w.guide.active i) (e : eqRow w.peel.family (hopBack x).1.1 ⬝ᵥ z ≠ 0) :
    Look.named d x.1.1.1.1.1.2 i.val := by
  obtain ⟨a,b,g⟩ := w.at_base s.1
  obtain ⟨k,m,f⟩ := w.at_column s.1 i
  exact (s.2 _ _).mpr (touching a k w.pos g (f.trans ((w.guide.falls i).mpr h))
    (by rw [b,m];exact Placed.source w l e))

end

end Look

end NR53.Front
