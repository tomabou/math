import GeneralMatching.Driver.Rank

/-!
付録 B の探索を一回の増加にまとめる。反復上限は初期の仕事量の上界に
停止の一歩を加えたもの。停止した時点で、残りの回数を消費せずに戻る。
-/
namespace GM.Driver
open WM WM.Machine WM.Machine.Code
noncomputable section

abbrev Input := Walk.Context × Walk.State

def trace (step : Input → Next) (z : Input) :=
  iterate (fun X => step (z.1,X)) (42*2^z.1.1.1+1) z.2

def search (step : Input → Next) (z : Input) : Finish.Situation :=
  (trace step z).elim (fun _ => ([],.empty,[])) id

def run (step : Input → Next) (z : Finish.Supply × Finish.Situation) :=
  search step (Launch.launch z)

variable {E : Walk.Context} {G : Network} {d : ℕ} {X Y : Walk.State} {M : Walk.World}
  {step : Walk.Context × Walk.State → Next} {p : Code ℝ step}

namespace P

def fuel : Code ℝ (fun z : Input => 42*2^z.1.1.1+1) :=
  ((nat 42).binary (arg.fst.fst.fst.seq Route.Game.P.width) .mulI).binary (atom .oneI) .plusI

def trace (p : Code ℝ step) : Code ℝ (Driver.trace step) :=
  loop fuel arg.snd (tick p)

def search (p : Code ℝ step) : Code ℝ (Driver.search step) :=
  caseSum (trace p) ((atom .nil).pair ((atom .empty).pair (atom .nil))) arg.snd

def run (p : Code ℝ step) : Code ℝ (Driver.run step) := Launch.P.launch.seq (search p)

theorem fuel_time (z : Input) : fuel.time z ≤ 22*z.1.1.1+210 := by
  have := Route.Game.P.width_time z.1.1.1
  unfold fuel; scalar_time; rw [nat_time]; omega

end P

theorem search_spec (a : Works p) (u : Walk.Resources E G) (h : Active E G d X) (pos : 0 < d) :
    Done E G d (search step (E,X)) ∧
    (P.search p).time (E,X) ≤ 43*rate E.1.1*2^E.1.1+22*E.1.1+250 := by
  have bound := h.limit u
  obtain ⟨y,eq,result,time⟩ := loop_result P.fuel arg.snd (tick p) (E,X)
    (Active E G d) (Done E G d) (rank E G d) (pay E G d)
    (fun _ => 0) (fun _ => rate E.1.1 * 2^E.1.1) h (Nat.lt_succ_of_le bound)
    (fun _ act => advance a u pos act)
  change trace step (E,X) = .inr y at eq
  rw [search,eq]
  refine ⟨result,?_⟩
  change (P.trace p).time (E,X) + 0 ≤ _ at time
  have := P.fuel_time (E,X)
  have le := Nat.mul_le_mul_left (rate E.1.1) bound
  rw [show rate E.1.1 * (42*2^E.1.1) = 42*rate E.1.1*2^E.1.1 by ring] at le
  unfold P.search
  rw [time_caseSum,eq]
  scalar_time
  simp only [Sum.elim,pay,arg,snd,time_seq,time_atom,Op.steps,Nat.mul_assoc] at *
  omega

/-- 42 単位の反復、停止、初期化と制御の費用を合わせた上界。 -/
def fee (n : ℕ) := (44*50000010)*square n*2^n

theorem growth (t : Near.Plan) : Growth.Bound t.D t.degree fee := by
  have h := ((((Growth.Bound.log t.D).plus 1).pow 2).times (44*50000010)).mul
    (Chain.pow_bound t.Dpos)
  exact h.cast (by unfold Near.Plan.degree; omega)

theorem run_spec {n m : ℕ} {w : GM.Edges} {b : Search.Files} {x : Finish.Situation}
    (a : Works p) (g : Finish.Domain n m w b G) (h : Finish.Valid n G x d) (pos : 0 < d) :
    2 ≤ d ∧ Finish.Valid n G (run step ((n,m,w,b),x)) (d-2) ∧
      (P.run p).time ((n,m,w,b),x) ≤ fee n := by
  obtain ⟨u,v,init⟩ := Launch.launch_spec g h
  obtain ⟨⟨two,valid⟩,time⟩ := search_spec a u v pos
  refine ⟨two,valid,?_⟩
  change (P.search p).time (Launch.launch ((n,m,w,b),x)) ≤ 43*rate n*2^n+22*n+250 at time
  have := Nat.mul_le_mul_left (square n) (show 1 ≤ 2^n from Nat.pow_pos (by decide))
  have := square_le n
  unfold P.run fee
  rw [time_seq]
  simp only [rate,Nat.mul_one,Nat.mul_assoc] at *
  omega

def augmenter (p : Code ℝ step) (a : Works p) : Finish.Augmenter :=
  ⟨run step,P.run p,fee,growth,fun g h pos => run_spec a g h pos⟩

end
end GM.Driver
