import FastLDMI.TS2.Write.Theory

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

theorem unchanged (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n) (f : Grid n l K)
    (i j : Fin a) (h : (∀ u, d u ≠ i) ∨ ∀ v, d v ≠ j) :
    atCell (cols z d t f).1 i j = atCell z i j := by
  have g : atCell (cols z d t f).1 i j = atCell (rows z d t f).1 i j :=
    run_off (d:=d) (t:=t) false f.col (rows z d t f) j i (h.symm.imp_left fun w k => w (t k))
  exact g.trans (run_off (d:=d) (t:=t) true f.row (z,[]) i j (h.imp_left fun w k => w (t k)))

theorem execute_ok (v : Function.Injective d) (u : Function.Injective t)
    (b : Match z d t M w f) :
    (execute z d t f).Ensures (fun r =>
      Filled z r.1 d M w ∧ r.1.grade = z.grade + Clock.delta r.2 ∧ r.2.length = l+l)
      (300*(a+1)*(l+1)) := by
  have e := updates z d t f
  refine ⟨?_,execute_time _ _ _ _ (by simpa using Fintype.card_le_of_injective d v)⟩
  rw [execute_val]
  exact ⟨⟨⟨fun i h => (heights_off _ _ _ i h).trans (congrFun e.2.2 i),
    unchanged z d t f⟩,fun i => (heights_on v _ _ (List.mem_finRange i)).trans (congrFun b.age i),
    primary v u b⟩,e.1,e.2.1⟩

end Write

end
end FastLDMI.TS2
