import FastLDMI.TS2.Cross.Base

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

def avg (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (i j : Fin n) :=
  (fun u => old z d (t u) j) ⬝ᵥ Z.add i

def entry (z : State a K) (d : Fin n → Fin a)
    (Z : Patch (Fin n) K l) (k i j : Fin n) (x : K) :=
  if i = k then (if j = k then 1 else 0) else
    if j = k then 0 else if i ∈ Z.active then x else old z d i j + x

theorem desired_fst (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (k i j : Fin n) :
    (desired z d t Z k i j).1 = entry z d Z k i j (avg z d t Z i j) := by
  simp only [desired,extendRows_row,entry]
  by_cases u : i = k
  · simp [u,Star.unitVec,Pi.single_apply]
  rw [if_neg u,if_neg u,liftArm,eraseHub]
  by_cases m : j = k
  · subst j;rw [Function.update_self,if_pos rfl]
  rw [Function.update_of_ne m,if_neg m]
  change Patch.row t Z i ⬝ᵥ (fun x => old z d x j) = _
  rw [dotProduct_comm,Patch.row]
  by_cases b : i ∈ Z.active
  · rw [if_pos b,if_pos b,Projection.lifted]
    rfl
  rw [if_neg b,if_neg b,dotProduct_add,Star.dot_unit,Projection.lifted]
  rfl

open scoped Classical in
theorem desired_snd (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (k i j : Fin n) :
    (desired z d t Z k i j).2 = true ↔ member z d t Z k i j := decide_eq_true_iff

end Cross

end
end FastLDMI.TS2
