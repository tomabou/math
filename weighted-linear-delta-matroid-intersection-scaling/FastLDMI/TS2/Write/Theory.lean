import FastLDMI.TS2.Write.Grid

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

variable {M : Fin n → Fin n → Value K} {w : Fin n → ℕ} {f : Grid n l K}

theorem updates (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (f : Grid n l K) : Stamp (cols z d t f) z (l+l) := by
  have c : Stamp (z,[]) z 0 := ⟨by simp,rfl,rfl⟩
  have b : Stamp (rows z d t f) z l := by
    simpa only [zero_add] using run_stamp true d t f.row c
  exact run_stamp false d t f.col b

theorem primary (v : Function.Injective d) (u : Function.Injective t)
    (b : Match z d t M w f) (i j : Fin n) :
    atCell (cols z d t f).1 (d i) (d j) = M i j := by
  by_cases c : ∃ k, t k = j
  · obtain ⟨k,rfl⟩ := c
    exact (run_on v u false f.col (rows z d t f) k i).trans (b.col k i)
  have q : ∀ k, t k ≠ j := not_exists.mp c
  have g : atCell (cols z d t f).1 (d i) (d j) = atCell (rows z d t f).1 (d i) (d j) :=
    run_off (d:=d) (t:=t) false f.col (rows z d t f) (d j) (d i) (Or.inl fun k => v.ne (q k))
  rw [g]
  by_cases r : ∃ k, t k = i
  · obtain ⟨k,rfl⟩ := r
    exact (run_on v u true f.row (z,[]) k j).trans (b.row k j)
  have h : ∀ k, t k ≠ i := not_exists.mp r
  rw [b.rest i j h q]
  exact run_off (d:=d) (t:=t) true f.row (z,[]) (d i) (d j) (Or.inl fun k => v.ne (h k))

end Write

end
end FastLDMI.TS2
