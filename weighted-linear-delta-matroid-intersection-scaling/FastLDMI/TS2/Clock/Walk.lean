import FastLDMI.TS2.Clock.Double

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
theorem walks (h : Budget δ K a D E) (op : Machine T S a K) (view : S → Surface a K)
    (n : ℕ) : Runs (walk δ op n) op view n D E := by
  induction n with
  | zero =>
    intro L x y c t l b m
    cases L with
    | nil => simp at l
    | cons j L =>
      simp only [List.length_cons,pow_zero] at b
      have z : L = [] := List.length_eq_zero_iff.mp (by omega)
      subst L
      exact one_done (n:=0) (j:=j) t.one (margin h 0 j)
  | succ n ih =>
    intro L x y c t l b m
    rcases L with _|⟨j,_|⟨k,Q⟩⟩
    · simp at l
    · exact one_done (n:=n+1) (j:=j) t.one (margin h (n+1) j)
    exact bind_done (n:=n) (j:=j) (k:=k) (L:=Q) (divide_ok ih h t (by simp) b m)


end Clock

end
end FastLDMI.TS2
