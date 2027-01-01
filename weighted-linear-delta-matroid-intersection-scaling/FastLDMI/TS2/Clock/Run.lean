import FastLDMI.TS2.Clock.Walk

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

def execute (δ : MM.Bank) (op : Machine T S a K) (n : ℕ) (L : Queue T a K) (x : S) := do
  let q ← one L
  let z ← walk δ op n L q x
  Pulse.fst z

theorem identity (Q : Msg a K) : replies 1 Q = Q := by
  simp [replies,show (1 : Surface a K).mulVec = id by ext; simp]

theorem empty (δ : MM.Bank) (op : Machine T S a K) (n : ℕ) (x : S) :
    (execute δ op n [] x).Ensures (· = x) 13 := by
  cases n <;> exact ⟨rfl,le_rfl⟩

theorem execute_ok (h : Budget δ K a D E) (t : Trace op view L x y c)
    (u : view x = 1) (m : mass L ≤ D) (l : L.length ≤ 2^n) :
    (execute δ op n L x).Ensures (· = y)
      (13+12*mass L+bill n E (mass L)+c) := by
  by_cases b : 0 < L.length
  · obtain ⟨r,v⟩ := walks h op view n t b l m
    rw [u,identity] at r v
    obtain ⟨g,w⟩ := one_ok L
    simp only [execute,Pulse.Ensures,bind_val,bind_time,Pulse.fst,g]
    exact ⟨r.1,by omega⟩
  have k : L = [] := List.length_eq_zero_iff.mp (by omega)
  subst L
  cases t
  exact (empty ..).mono (by omega)

end Clock

end
end FastLDMI.TS2
