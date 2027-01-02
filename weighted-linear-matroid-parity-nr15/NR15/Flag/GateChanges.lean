import NR15.Flag.GateAnchor

/-! Full switch sequence using only order and the physical projections
onto individual heavy arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}

structure Changes (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (order : J → ℕ) where
  n : ℕ
  atArm : ℕ → J
  byArm : ℕ → J
  add : ℕ → F
  anchor : ∀ j < n, Anchor A start hub o stem v arm order (atArm j) (byArm j) (add j)
  sorted : ∀ j, j+1 < n → order (atArm j) < order (atArm (j+1))
  changed : ∀ j, j+1 < n → byArm j ≠ byArm (j+1)

namespace Changes
variable (r : Changes A start hub o stem v arm order)

local notation "G" => gate A start hub o stem v arm order

def run (q : Function.Injective order)
    (l : Legs A start hub o stem v arm) : Run o stem v start hub arm A where
  n := r.n
  source := r.atArm
  before := l.slice order ∘ r.atArm
  correction := arm ∘ r.byArm
  coeff := r.add
  active := fun i h => (r.anchor i h).nonzero
  independent := fun i h m => (r.anchor i h).live m.1
  fresh := by
    intro j h
    have t : order (r.byArm j) < order (r.atArm j) := (r.anchor j h).old.old
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton _)] using! l.fresh t t
  last := fun i h => ((r.anchor i h).particular l).bounded

  between := by
    intro i h
    exact ((r.anchor i (by omega)).span l).le.trans (l.before (r.sorted i h))
  unused := by
    intro i h
    have x : order (r.byArm i) < order (r.atArm i) := (r.anchor i (by omega)).old.old
    have y : order (r.byArm (i+1)) < order (r.atArm (i+1)) := (r.anchor _ h).old.old
    exact l.fresh (x.trans (r.sorted _ h)) y
  changes := by
    intro i h t k
    have f := (r.anchor (i+1) h).old
    have b := r.sorted i h
    have u := prior_visible (r.anchor _ (by omega : i < r.n)).old f
      (below (prior_mono b.le)) b q (r.changed _ h)
    have y := l.forward u
    have z := (l.slice order (r.atArm (i+1))).add_mem k
      ((l.slice order (r.atArm (i+1))).smul_mem t y)
    apply (r.anchor _ h).live
    simpa using z.1

def enclose (q : Function.Injective order)
    (m : Legs A start hub o stem v arm)
    {j L : ℕ} (b : j < r.n)
    (l : order (r.atArm (j-1)) < order i)
    (u : order i ≤ order (r.atArm j))
    (x : L + 2 ≤ j+1) (y : L + 1 + j ≤ r.n) :
    (G i).Enclosed L where
  run := r.run q m
  j := j
  index := b
  before := ((r.anchor _ (by omega : j-1 < r.n)).span m).le.trans (below (extend_prior l))
  after := first ((below (prior_mono u)).trans m.forward)
  left := x
  right := y

end Changes
end NR15.Flag.Pf.Tag.Setting
