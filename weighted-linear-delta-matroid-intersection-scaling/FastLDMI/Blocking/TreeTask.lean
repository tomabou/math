import FastLDMI.Arms.Query
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Interface for capped ordinary parity search. The two supplied square-root
bounds can be chosen independently for each invocation and are proof data only. -/

namespace FastLDMI.Blocking.Tree
open LDMI Arms.Query Scaling Finset

structure Catalog where
  task : ∀ {T L K : Type} [Fintype T] [Fintype L] [DecidableEq T] [DecidableEq L]
    [Field K] [DecidableEq K], Axis T → Axis L → Ordinary T L K

noncomputable def fee (c : ℝ) (ε : ℝ) (n : ℕ) : ℕ := ⌈c*(n : ℝ)^ε⌉₊

def budget (f n m w a : ℕ) := f * (n^2*w + n*m*a)

structure Uniform (p : Catalog) (c ε : ℝ) : Prop where
  pos : 0 < c
  det : ∀ {T L K : Type} [Fintype T] [Fintype L] [DecidableEq T] [DecidableEq L]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis L),
      Task.Deterministic (p.task (K:=K) tt ll)
  run : ∀ {T L K : Type} [Fintype T] [Fintype L] [DecidableEq T] [DecidableEq L]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis L)
    {A : LDMI.Mat (Axes T L) K} (live : Finset T) {goal n m w : ℕ},
    Alt A → (∀ d, Reg A (axes ∅ d) → d = ∅) → 0 < goal →
    1 + Fintype.card T + 2*Fintype.card L ≤ n → n ≤ m^2 → goal ≤ w^2 →
    ∃ t d g, Task.Under (p.task tt ll) (A,live,goal) (t,d)
      (budget (fee c ε n) n m w d.card) ∧ Selected A live goal t d g

end FastLDMI.Blocking.Tree
