import NR15.Flag.LeafRoute
import NR53.RectLink
import NR53.ActivityInherit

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
open Branched.Rescan.Period
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys Phys.Bands Packing


theorem cold_height {i : Fin n} (p : w.guide.stage.level i ≠ 2) :
    (w.stored i).2.1 = (piles n x i).2.1 := by
  rw [stored,Save.record]
  split
  · rfl
  rw [Save.update,ite_eq_right p]
  split <;> rfl

theorem flat_after {i : Fin n} (p : w.guide.stage.level i ≠ 2)
    (f : (piles n x i).2.1 = 0) :
    (piles n (hopBack x) i).2.1 = 0 ∧ w.peel.pin i = w.guide.stage.pin i ∧
    ¬ w.opening (w.parts.ofAxis i) := by
  have e := (w.cold_height p).trans f
  have d := flat_kept w.peel i e
  rw [StepView.newpile w,Peel.pile,ite_eq_right d]
  exact ⟨e,(Released.kept w.peel d).1,d⟩

def reserve (w : Look R x P) (i : Fin n) :=
  w.guide.stage.level i ≠ 2 ∧ 0 < (piles n x i).2.1

include v
theorem reserve_back (i : Fin n) (z : v.reserve i) : w.reserve i := by
  have g := mt (w.grows v i) z.1
  exact ⟨g,Nat.pos_of_ne_zero fun d => z.2.ne (w.flat_after g d).1.symm⟩

theorem join_layer (b : Layered n x) (i : Fin n) (l : w.guide.stage.level i = 2)
    (big : 3 ≤ (w.guide.stage.groupAt i).card)
    (same : w.guide.stage.marks w.dye i = v.guide.stage.marks w.dye i) :
    w.guide.stage.pin i = v.guide.stage.pin i ∨
      w.dye (w.guide.stage.pin i) = true ∧ w.dye (v.guide.stage.pin i) = false := by
  have inside (j) (e : j ∈ w.guide.stage.groupAt i) :
      w.peel.hubs.ofAxis j = w.peel.hubs.ofAxis i := by
    apply (home_iff w.peel.hubs j i).mp
    change w.reveals.children.pin j = w.reveals.children.pin i
    rw [(w.stays _ ((Stage.group_same e).trans l)).1,(w.stays _ l).1]
    exact w.guide.stage.member.mp e
  have many : w.peel.hubs.Broad (w.peel.hubs.ofAxis i) := by
    by_contra d
    obtain ⟨a,_,_,e⟩ := one_tip d
    let r := Wedge.home w.peel.hubs i
    have sub : w.guide.stage.groupAt i ⊆ {a,r} := by
      intro j h
      exact mem_insert.mpr (or_iff_not_imp_right.mpr fun ne =>
        e j (inside j h) (fun x => ne (mem_singleton.mpr x)))
    have h := (card_le_card sub).trans (card_insert_le a {r})
    rw [card_singleton] at h
    omega
  have q := v.retained_layer (b.hop w) i (w.grows v i l) ⟨many.two⟩ (fun j y m => inside j
    (by
      have z : j ∈ w.guide.stage.marks w.dye i := by rw [same]; exact mem_filter.mpr ⟨y,m⟩
      exact (mem_filter.mp z).1))
  have a : w.guide.stage.pin i = Wedge.home w.peel.hubs i := (w.stays _ l).1.symm
  rw [a]
  exact q


open Activity
variable {i : Fin n}

theorem inherit_layer (o : Layered n x)
    (safe : w.reserve i → v.reserve i) (l : v.guide.stage.level i ≠ 2)
    (e : 3 ≤ (v.guide.stage.groupAt i).card)
    (r : ∀ j ∈ w.guide.stage.groupAt i, w.dye j = true → j ∈ v.guide.stage.groupAt i) :
    linked w.dye (v.guide.stage.pin i) (w.guide.stage.pin i) := by
  have d := w.cold_group v l
  have m := three_wide e (w.peel.pin i)
  rw [d] at m
  rw [w.cold_child v l]
  by_cases f : (piles n x i).2.1 = 0
  · exact .inl (w.flat_after (mt (w.grows v i) l) f).2.1
  have t := (safe ⟨mt (w.grows v i) l, Nat.pos_of_ne_zero f⟩).2
  rw [StepView.newpile w] at t
  refine child_route w.peel i (o.root w) t m ?_
  intro j y t
  rw [← d]
  exact r j (w.guide.stage.member.mpr (congrArg Subtype.val y)) t

theorem continuous_layer (o : Layered n x)
    (safe : w.reserve i → v.reserve i) (l : v.guide.stage.level i ≠ 2)
    (e : 3 ≤ (v.guide.stage.groupAt i).card)
    (r : ∀ j ∈ w.guide.stage.groupAt i, w.dye j = true → j ∈ v.guide.stage.groupAt i)
    (k : ∀ j ∈ w.guide.stage.groupAt i, w.dye (w.guide.stage.pin i) = w.dye j →
      j ∈ v.guide.stage.groupAt i) (u : w.guide.stage.level i = 1) (h : w.guide.stage.pin i = i) :
    Falling v.guide.stage i := by
  obtain ⟨b,g,_⟩ := w.cold_transfer v l u k
  rcases w.inherit_layer v o safe l e r with z|⟨z,f⟩
  · exact .inr ⟨b,z.trans h⟩
  · simp [g,z] at f


end Look
end NR53.Front
