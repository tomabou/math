import FastLDMI.TS2.Clock.Trace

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

theorem Trace.mono (h : Trace op view L x y c) (w : c ≤ d) : Trace op view L x y d := by
  cases h
  · exact .nil _ _
  exact .cons (by assumption) (by assumption) (by omega)

theorem Trace.append (u : Trace op view L x y c) (v : Trace op view M y z d) :
    Trace op view (L++M) x z (c+d) := by
  induction u with
  | nil => exact v.mono (by omega)
  | cons s t p ih => exact .cons s (ih v) (by omega)

theorem Trace.split (u : Trace op view (L++M) x z n) :
    ∃ y c d, Trace op view L x y c ∧ Trace op view M y z d ∧ c+d ≤ n := by
  induction L generalizing x n with
  | nil => exact ⟨x,0,n,.nil _ _,u,by omega⟩
  | cons j L ih =>
    rw [List.cons_append] at u
    cases u with
    | @cons _ _ _ w _ a _ _ s t p =>
      obtain ⟨y,c,d,g,h,q⟩ := ih t
      exact ⟨y,a+c,d,.cons s g le_rfl,h,by omega⟩

theorem Trace.one (u : Trace op view [j] x z n) :
    (op j.1 (replies (view x) (raw [j])) x).Ensures (changes view x z (mass [j])) n := by
  cases u with
  | cons s t p =>
    cases t
    simp only [raw,List.flatMap_cons,List.flatMap_nil,List.append_nil,mass_cons,mass_nil,add_zero]
    exact Pulse.Ensures.mono s (by omega)

end Clock

end
end FastLDMI.TS2
