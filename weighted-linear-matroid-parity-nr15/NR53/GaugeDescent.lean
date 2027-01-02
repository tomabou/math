import NR53.ColdClose
import NR53.RectEarn

/-! If neither an opening nor a change of stage explains the next event, a growing component has a tie at the end of the motion. -/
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
open Phys.Roll Phys.Reader.Collect
open Phys Phys.Bands Packing

include v

theorem tie_at_end (e : ∀ i, v.due i = w.due i) (y : v.guide.stage = w.guide.stage) :
    w.guide.stage.Overtake w.price := by
  have l : elapsed x < leftTime x := Nat.sub_pos_iff_lt.mp v.positive
  have m : Scene (startHubs w.peel.hubs (climb x).1.1) w.peel.mat
      (w.peel.ray (w.guide.pullRow D.c)) (evalAt n (climb x).1.1.1.2) (x.1.1.2.1-elapsed x) :=
    v.state.root.scene
  conv at m => arg 4; rw [w.priced]
  refine retime m y ?_ (w.event l) (fun i f => w.sealed_parts v e _ (w.trigger l _ f))
  obtain ⟨b,d⟩ := w.peel.identity (w.guide.pullRow D.c) (w.sealed_parts v e)
  rw [b,d]
  exact Retains.outside ..

theorem total_strict (b : Ordered n x) (e : ∀ i, v.due i = w.due i)
    (y : v.guide.stage = w.guide.stage) : w.totalAt < v.totalAt := by
  obtain ⟨i,h,p,t⟩ := w.tie_at_end v e y
  rw [← y] at h p t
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
  exact sum_lt_sum (fun i _ => gain i) ⟨i,mem_univ _,lt_of_le_of_ne (gain i)
    (fun c => ((earn i h).2 c).2 p t)⟩

end

/-! An additive potential for the number of events with a rectangular, row-sensitive bound. -/
section

include w
open Stages
open Phys.Roll Phys.Reader.Collect
open Phys Phys.Bands Packing

def capacity := (∑ i, w.due i) + w.guide.stage.hotOnly.credit +
    (n*(16*x.1.1.1.1.1.2+16) - w.totalAt)

theorem capacity_le : w.capacity ≤
    2*mass n (Phys.Roll.layer x) + n*(16*x.1.1.1.1.1.2+23) := by
  have b (i : Fin n) (_ : i ∈ univ) : w.due i ≤ 2*scoreAt (Phys.Roll.layer x) i + 1 := by
    unfold due
    split_ifs <;> omega
  have q : ∑ i, w.due i ≤ 2*mass n (Phys.Roll.layer x) + n := by
    simpa only [Phys.Reader.Collect.mass,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] using sum_le_sum b
  have y := w.guide.stage.hotOnly.bound
  rw [Fintype.card_fin] at y
  unfold capacity
  rw [show n*(16*x.1.1.1.1.1.2+23) = n*(16*x.1.1.1.1.1.2+16)+7*n by ring]
  omega

include v
theorem capacity_lt (o : Ordered n x) : v.capacity < w.capacity := by
  have r := (Stage.hot_joins w.stays (w.arrives.joins v.prefer)).pay
  have l (i) (_ : i ∈ univ) := w.due_le v i
  have g := w.earns v o
  have c : v.totalAt ≤ n*(16*x.1.1.1.1.1.2+16) := v.total_bound
  change (∑ i, v.due i) + v.guide.stage.hotOnly.credit +
    (n*(16*x.1.1.1.1.1.2+16) - v.totalAt) < _
  unfold capacity
  rcases r.1.eq_or_lt with e|e
  · rcases (sum_le_sum l).eq_or_lt with z|z
    · have q := Stage.same_ext (r.2 e)
      have b (i) : v.due i = w.due i :=
        le_antisymm (l i (mem_univ _)) (by
          by_contra! u
          exact (sum_lt_sum l ⟨i,mem_univ _,u⟩).ne z)
      have same : v.guide.stage = w.guide.stage := by
        apply Stage.same_ext
        intro i
        by_cases g : v.guide.stage.level i < 2
        · exact w.cold_equal v b i g
        have d : v.guide.stage.level i = 2 := le_antisymm (v.guide.stage.max _) (by omega)
        have k : w.guide.stage.level i = 2 := Stage.hot_level.mp (by
          rw [← q];exact Stage.hot_level.mpr d)
        exact ⟨by simpa only [Stage.hotOnly,d,k,↓reduceIte] using
          congrArg (fun a : Stage (Fin n) => a.pin i) q,d.trans k.symm⟩
      have y := w.total_strict v o b same
      omega
    · omega
  · have := sum_le_sum l
    omega

end

end Look

end NR53.Front
