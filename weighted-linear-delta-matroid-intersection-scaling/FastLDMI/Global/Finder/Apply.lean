import FastLDMI.Global.Finder.Plan

/-! # Simultaneous updates for a fixed crossed interval -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable 
    {M R L a n x y f h c : ℕ}

variable {m b k t e r : ℕ}
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W]
open Shear Pulse 
variable {C : Finset V} {B : Matrix V W K}
  {β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {q : V → ℤ} {bills : ℤ → ℕ}
  {P : List (Shear.Term V W K)} {s : List (List V)}
variable [DecidableEq K]

theorem scatter_ok (F : Frame T K v w C M L a n m β R)
    (t : P.length ≤ R*(M*L)) (p : Parcel.Spread q P bills) (h : ∀ i, bills i ≤ R+e)
    (B : Matrix V W K) :
    (scatter T v w C M L n m q P B).Ensures (Parcel.Total C P B)
      (20000*β*allowance M L a n m R P.length e) := by
  let s := (Parcel.plan v C q (stripe M L n m ^ 2)).val
  have z : Parcel.Ready q C (stripe M L n m ^ 2) s :=
    Parcel.ready v C q (Nat.one_le_pow 2 _ (le_max_left 1 _))
  apply Ensures.mono _ (F.effort z t p h B)
  unfold scatter
  apply Pulse.fixed (choose_val F.box) choose_le
  apply Pulse.fixed (External.sq_val _) (External.sq_le _).le
  apply after_time (Parcel.plan_le ..)
  refine ⟨?_,le_rfl⟩
  intro j i
  rw [Parcel.grid_ok F.engine z.width z.index.nodup]
  simp only [z.index.mem]

end Inventory

end
end FastLDMI.Global.Finder
