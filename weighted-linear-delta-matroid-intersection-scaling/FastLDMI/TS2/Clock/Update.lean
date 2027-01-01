import FastLDMI.TS2.Clock.Merge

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

theorem advance_ok (y : Budget δ K a D E) (b : U.length ≤ D) (p : Q.length ≤ D)
    (G : Surface a K) :
    (advance δ U Q (replies G Q)).Ensures (· = replies (G+delta U) Q)
      (150*E*(U.length+Q.length+1)) := by
  cases Q with
  | nil =>
    have h := y.room
    refine ⟨rfl,?_⟩
    change 9 ≤ 150*E*(U.length+0+1)
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (150*E) (by omega))
  | cons x Q =>
    let L := x::Q
    have z : 0 < L.length := by simp [L]
    have t := wave_time y b p z
    have e := wave_val y.good U L z
    obtain ⟨j,c⟩ := merge_ok G (delta U) L
    change ((do
      let l ← wave δ U L
      merge (replies G L) l).val = _) ∧
      4+1+(3+(do let l ← wave δ U L; merge (replies G L) l).time) ≤ _
    simp only [bind_val,bind_time,e]
    refine ⟨j,?_⟩
    have v := Nat.mul_le_mul_right (x::Q).length y.room
    unfold L at *
    linarith only [v,t,c,y.room,Nat.zero_le a,Nat.zero_le (x::Q).length,
      Nat.zero_le (a*(x::Q).length),Nat.zero_le (E*U.length)]

theorem budget {ε H : ℝ} {u : ℕ}
    (g : δ.Performance ε H) (n : 0 ≤ ε) (i : a ≤ D) (p : 0 < D)
    (z : D ≤ u^4) (f : TimeSplit.fee H ε D ≤ C) (K : Type) [Field K] :
    Budget δ K a D ((2*C+300)*D*u) := by
  have e : 0 < u := by by_contra! r;simp [show u = 0 by omega] at z;omega
  refine ⟨g.good,?_,?_,?_⟩
  · refine le_trans ?_ (Nat.le_mul_of_pos_right _ e)
    nlinarith
  · intro b r x y
    refine (TimeSplit.wide g n K p i x y z).trans ?_
    rw [show r+b+1 = b+r+1 by omega]
    rw [mul_right_comm _ u,←mul_assoc]
    gcongr
    omega
  intro b r x y j
  refine (TimeSplit.panel_cost g n K b a j y (y.trans z)).trans ?_
  have h := Nat.mul_le_mul (show TimeSplit.fee H ε D + 128 ≤ C+150 by omega)
    (show b+r ≤ b+r+1 by omega)
  have t := Nat.mul_le_mul_right u (Nat.mul_le_mul h (show a+r ≤ 2*D by omega))
  exact t.trans_eq (by ring)

end Clock

end
end FastLDMI.TS2
