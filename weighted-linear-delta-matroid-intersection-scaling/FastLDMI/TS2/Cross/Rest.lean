import FastLDMI.TS2.Cross.Formula

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Cross

open Compress Physical Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a n l : ℕ} {d : Fin n → Fin a}
    {z : State a K} {t : Fin l → Fin n} {π : Fin n → Fin l}
    {Z : Patch (Fin n) K l} {w : Fin n → ℕ} {i j h k : Fin n} {r u : Fin l}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {f : Clock.Row n K}
    {o : Local.Desk K} {E : ℕ} {mode : Bool}

variable {v : Sound z d t π Z s h k w B f}

theorem member_iff :
    member z d t Z k i j ↔ i ≠ k ∧ ((i ∉ Z.active ∧ slot z d i j = true) ∨
      ∃ u ∈ Z.part i, slot z d (t u) j = true) := by
  by_cases a : i ∈ Z.active
  · simp [member,Patch.support,a]
  simp [member,Patch.support,a]

namespace Sound
variable (v : Sound z d t π Z s h k w B f)
include v

theorem avg_zero (u : i ∉ Z.active) (e : j ∉ Z.active) : avg z d t Z i j = 0 := by
  unfold avg dotProduct
  apply sum_eq_zero
  intro r _
  by_cases b : Z.add i r = 0
  · exact mul_eq_zero_of_right _ b
  exact mul_eq_zero_of_left (v.edge _ (v.ready.only _ u r b) _ (fun m => e (v.ready.rim m))) _

theorem no_part (u : i ∉ Z.active) (e : j ∉ Z.active)
    (b : r ∈ Z.part i) : slot z d (t r) j = false := by
  have c := (off_rim.mp (show j ∉ Rim s h from fun y => e (v.ready.rim y))).1
  exact v.block _ _ fun q => v.ready.side _ u _ b (q.trans c)

theorem rest (u : ∀ r, t r ≠ i) (e : ∀ r, t r ≠ j) :
    desired z d t Z k i j = Write.atCell z (d i) (d j) := by
  have x : i ∉ Z.active := mt v.core.mp (not_exists.mpr u)
  have y : j ∉ Z.active := mt v.core.mp (not_exists.mpr e)
  have b : i ≠ k := fun r => x (r.symm ▸ v.ready.hit)
  have c : j ≠ k := fun r => y (r.symm ▸ v.ready.hit)
  refine Prod.ext ?_ (Bool.eq_iff_iff.mpr ?_)
  · rw [desired_fst,v.avg_zero x y,entry,if_neg b,if_neg c,if_neg x,add_zero]
    rfl
  rw [desired_snd,member_iff]
  simp only [b,x,true_and,ne_eq,not_false_eq_true]
  constructor
  · rintro (r|⟨m,r,h⟩)
    · exact r
    rw [v.no_part x y r] at h
    contradiction
  exact Or.inl

end Sound

end Cross

end
end FastLDMI.TS2
