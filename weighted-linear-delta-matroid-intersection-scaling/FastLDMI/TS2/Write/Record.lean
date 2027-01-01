import FastLDMI.TS2.Write.Patch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Write

open Physical
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {a n m l : ℕ} {s : Bool} {r i j b c : Fin a}
    {z y x : State a K} {E : Clock.Edits a K}

variable {R : Fin a → Value K}

variable {d : Fin n → Fin a} {V : Fin n → Value K}

variable {p : Package a K} {t : Fin l → Fin n} {U : Fin l → Fin n → Value K} {k : Fin l}

theorem patch_stamp (s : Bool) (d : Fin n → Fin a) (r : Fin a) (V : Fin n → Value K)
    (u : Stamp p x l) : Stamp (patch s d r V p).val x (l+1) := by
  rw [patch_val]
  dsimp only [Stamp]
  refine ⟨?_,congrArg (·+1) u.2.1,(assign_age ..).trans u.2.2⟩
  rw [line_eq,Clock.delta_cons,u.1]
  abel

theorem patch_on (v : Function.Injective d) (s : Bool) (r : Fin a)
    (V : Fin n → Value K) (p : Package a K) (j : Fin n) :
    get s (patch s d r V p).val.1 r (d j) = V j := by
  rw [patch_val]
  dsimp only
  rw [line_read,if_pos rfl]
  exact paint_on v _ _ (List.mem_finRange j)

theorem patch_off (s : Bool) (r : Fin a) (V : Fin n → Value K) (p : Package a K)
    (i j : Fin a) (w : i ≠ r ∨ ∀ b, d b ≠ j) :
    get s (patch s d r V p).val.1 i j = get s p.1 i j := by
  rw [patch_val]
  dsimp only
  rw [line_read]
  split
  · rename_i h
    rw [h]
    exact paint_off _ _ _ j (w.resolve_left (not_not.mpr h))
  rfl

def draw (s : Bool) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (U : Fin l → Fin n → Value K) (k : Fin l) (p : Package a K) := do
  let i ← read t k
  let r ← read d i
  let v ← read U k
  patch s d r v p

def paintAll (s : Bool) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (U : Fin l → Fin n → Value K) (p : Package a K) (L : List (Fin l)) :=
  roll L ref p (draw s d t U)

theorem cons (s : Bool) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (U : Fin l → Fin n → Value K) (p : Package a K) (k : Fin l) (L : List (Fin l)) :
    (paintAll s d t U p (k::L)).val =
      (patch s d (d (t k)) (U k) (paintAll s d t U p L).val).val := rfl

end Write

end
end FastLDMI.TS2
