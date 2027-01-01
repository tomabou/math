import FastLDMI.TS2.Clock.Divide

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

variable {E : ℕ} {Q : Msg a K} {U : Edits a K} {G : Surface a K}

variable {T S : Type} {op : Machine T S a K} {view : S → Surface a K}
    {L M : Queue T a K} {x y z : S} {j : Job T a K}

variable {go : Solver T S a K}

set_option maxHeartbeats 50000
theorem margin (h : Budget δ K a D E) (n : ℕ) (j : Job T a K) :
    10 ≤ bill n E (mass [j]) := by
  have q := h.room
  unfold bill
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (show 0 < mass [j] by simp [load]))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (show 0 < E by omega))
  omega


theorem one_done {Q : Msg a K} {P : Result S a K → Prop}
    (p : (op j.1 Q x).Ensures P c) (i : 10 ≤ d) :
    (walk δ op n [j] Q x).Ensures P (d+c) := by
  have k := p.2
  cases n <;> rw [walk] <;> simp only [router,Pulse.inspect,Pulse.Ensures,Pulse.fst,bind_val,bind_time]
    <;> exact ⟨p.1,by omega⟩


end Clock

end
end FastLDMI.TS2
