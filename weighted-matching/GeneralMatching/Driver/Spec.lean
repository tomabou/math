import GeneralMatching.Launch.Theorem

/-!
探索の一歩の仕様。継続なら残りの仕事量を減らし、停止なら
未被覆の根が二つ減った状態を出力する。どちらも正の費用を計上する。
-/
namespace GM.Driver
open WM WM.Machine WM.Machine.Code
noncomputable section

abbrev Next := Walk.State ⊕ Finish.Situation

def StepOk (E : Walk.Context) (G : Network) (d : ℕ) (X : Walk.State) (M : Walk.World)
    (v : Next) (count : ℕ) : Prop :=
  v.elim
    (fun Y => ∃ N, Walk.Good E G d Y N ∧
      3 * Walk.rank E G Y N + count ≤ 3 * Walk.rank E G X M)
    (fun a => 2 ≤ d ∧ Finish.Valid E.1.1 G a (d-2) ∧ count ≤ 2^E.1.1)

def Works {step : Walk.Context × Walk.State → Next} (p : Code ℝ step) :=
  ∀ {E : Walk.Context} {G : Network} {d : ℕ} {X : Walk.State} {M : Walk.World},
    Walk.Resources E G → Walk.Good E G d X M → 0 < d →
    ∃ c, StepOk E G d X M (step (E,X)) c ∧ 1 ≤ c ∧
      p.time (E,X) ≤ 50000000*square E.1.1*c

end
end GM.Driver
