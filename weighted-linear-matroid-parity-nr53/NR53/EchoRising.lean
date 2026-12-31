import NR53.EchoStable
import NR53.EchoFlags

/-! After an interval without an opening, positive relative velocities exclude equality. The preceding stage is an arrival certificate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.EchoCheck
open Finset Matrix Skew Skew.Hubs Wedge Stages
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
variable {m : Mid F} {w : Motion} {l : Reply F} {q : Mem ℕ}

theorem powered (u : Stacked R x P) : OnRoot R (armed x) :=
  ⟨u.root.data,u.root.pair,u.root.base,u.root.same⟩

variable (v : Look R x P)
include v

theorem uncut (z : closed (climb x) = true) : v.reveals.children = v.guide.stage := by
  apply Stage.same_ext
  intro i
  have u : ¬v.opening (v.parts.ofAxis i) :=
    fun t => (closed_iff _).mp z i.val (i.isLt.trans_eq v.state.root.data.length.symm)
      ((v.flags i).mpr t)
  exact ⟨v.reveals.keep i u,ite_eq_right u⟩

theorem transfer (z : closed (climb x) = true) :
    Arrives v.guide.stage (startHubs v.peel.hubs (armed (hopBack x))) := by
  rw [← uncut v z]
  exact v.arrives

theorem growing (j i : Fin n) (r : j.val < x.1.1.1.1.1.2)
    (u : (climb x).1.1.1.1.2.2.1 j.val i.val ≠ 0)
    (k : 0 < (tap (contact x) n i.val).2 + (tap (contact x) n j.val).2) :
    0 < (climb x).1.1.1.2 i.val + (climb x).1.1.1.2 j.val := by
  have h : v.guide.vec j ⬝ᵥ D.B *ᵥ v.guide.vec i ≠ 0 := by
    intro m
    apply u
    exact (v.state.root.turns v.view j i r).trans (by simp [Guide.outside,m])
  have s := (v.state.root.scene.adapted v.guide j i).1 h
  rw [tap,tab_in _ _ i.isLt,tab_in _ _ j.isLt] at k
  change 0 < rateAt (contact x) i.val + rateAt (contact x) j.val at k
  rw [v.view.speed,v.view.speed] at k
  change 0 < evalAt n (climb x).1.1.1.2 i + evalAt n (climb x).1.1.1.2 j
  rw [v.priced,Look.price,Guide.advance,Guide.advance,add_add_add_comm,← mul_add]
  exact add_pos_of_nonneg_of_pos (by rwa [add_comm]) (mul_pos (by exact_mod_cast v.pos) k)

theorem increasing (z : closed (climb x) = true) :
    rising (armed (hopBack x)) (tap (contact x) n) := by
  have h := v.state.root.data
  rw [no_open (h.bound.trans_eq h.length.symm) z]
  intro j r i a u k
  exact growing v ⟨j,r.trans_le h.bound⟩ ⟨i,a.trans_eq h.length⟩ r u k

end NR53.Front.EchoCheck
