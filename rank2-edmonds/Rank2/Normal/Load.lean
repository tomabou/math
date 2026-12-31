import Rank2.Normal.Syntax

/-! An input coefficient is behind at most three table indices. Each
index and each access costs one. All other sources use one index. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Normal
open Run Audit

variable {A B C : Wire} {n p m l d b w : ℕ} {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {v : Sources A d} {x : A K} {y : Fin d → K} {z : K}

def Ready (h : K → ℕ) (v : Sources A d) (x : A K) (y : Fin d → K) : Prop :=
  ∀ i, Meets ((v i).run h x) (y i) 6 0

theorem Ready.extend (hv : Ready h v x y) (z : K) :
    Ready h (Normal.extend v) (x, fun _ => z) (Tree.attach z y) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Normal.extend,Fin.cons_zero,Tree.attach_zero,Code.atIdx,
      Code.run,Meets,Run.bind,Run.step,Run.pure]
    decide
  | succ i =>
    rw [Normal.extend,Fin.cons_succ,Tree.attach_succ]
    simpa only [Code.run,Meets,Run.bind,Run.pure,Nat.zero_add,Nat.zero_max] using hv i

theorem fetch_ok (h : K → ℕ) (a : Data n p m K) (u : Address n p m) :
    Meets ((fetch u).run h a) (readEntry a u) 6 0 := by
  rcases u with ⟨i,j⟩|⟨k,i,j⟩|⟨k,i,j⟩ <;>
    simp only [fetch,readEntry,Code.atIdx,Code.run,Meets,Run.bind,Run.pure,Run.step] <;>
    decide

theorem ready (h : K → ℕ) (a : Data n p m K) :
    Ready h (sources n p m) a (input a) := fun _ => fetch_ok _ _ _

theorem Ready.test (hv : Ready h v x y) (i : Fin d) :
    Meets ((v i).isZero.run h x) (decide (y i = 0)) 7 0 := by
  simp only [Meets,Code.run,bind_val,bind_work,bind_peak,Run.step,(hv i).1,true_and]
  have hw := (hv i).2.1
  have hh := (hv i).2.2
  exact ⟨by omega,by omega⟩

end Rank2.Normal
