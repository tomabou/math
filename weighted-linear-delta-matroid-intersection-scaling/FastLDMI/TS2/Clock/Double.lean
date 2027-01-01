import FastLDMI.TS2.Clock.Margin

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
theorem routed {Q : Msg a K} {P : Result S a K → Prop} {k : Job T a K}
    (u : Unit → Pulse (Result S a K)) (p : P (u ()).val ∧ 10+(u ()).time ≤ c) :
    (router op (j::k::L) Q x n u).Ensures P c := by
  simp only [router,Pulse.inspect,Pulse.Ensures,bind_time,bind_val,ref_time]
  have i := p.2
  exact ⟨p.1,by omega⟩

theorem bind_done {Q : Msg a K} {P : Result S a K → Prop} {k : Job T a K}
    (p : let u := divideQ δ (walk δ op n) (halves (j::k::L)) Q x
         P u.val ∧ 10+u.time ≤ c) :
    (walk δ op (n+1) (j::k::L) Q x).Ensures P c := by
  rw [walk]
  exact routed (op:=op) (j:=j) (k:=k) (L:=L) (n:=n) (P:=P) (Q:=Q) (x:=x)
    (fun _ => divideQ δ (walk δ op n) (halves (j::k::L)) Q x) p

end Clock

end
end FastLDMI.TS2
