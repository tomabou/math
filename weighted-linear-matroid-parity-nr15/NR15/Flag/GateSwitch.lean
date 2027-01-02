import NR15.Flag.GateSeed

/-! Any subsequence of consecutive distinct nonzero representatives
gives a valuation comparison sequence, including omitted positions
and intervening changes of the other color. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}

variable [Fintype H] {p : H} {order : J → ℕ}
  {better : Choice o → Choice o → Prop} {a : Choice o}

structure Switches (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (order : J → ℕ) where
  n : ℕ
  atArm : ℕ → J
  byArm : ℕ → J
  add : ℕ → F
  seed : ∀ j < n, Seed A start hub o stem v arm order (atArm j) (byArm j) (add j)
  sorted : ∀ j, j+1 < n → order (atArm j) < order (atArm (j+1))
  changed : ∀ j, j+1 < n → byArm j ≠ byArm (j+1)

namespace Switches
variable (r : Switches A start (stem p) o stem v arm order)

local notation "G" => gate A start (stem p) o stem v arm order

def run (q : Function.Injective order)
    (best : Top A start (stem p) o stem v better a)
    (m : Heavy.Arms o p stem v arm) :
    Run o stem v start (stem p) arm A where
  n := r.n
  source := r.atArm
  before := fun i => (G (r.atArm i)).initial
  correction := arm ∘ r.byArm
  coeff := r.add
  active := fun i h => (r.seed i h).nonzero
  independent := fun i h => (r.seed i h).old.live

  fresh := by
    intro j h
    have x : arm (r.byArm j) ∈ Submodule.span F (arm '' prior order (r.atArm j)) :=
      Submodule.subset_span ⟨_,(r.seed j h).old.old,rfl⟩
    have y := choice_in (A:=A) (start:=start) x x m (j:=r.atArm j) (lt_irrefl (order (r.atArm j)))
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton _)] using! y
  last := fun i h => (r.seed i h).correction.bounded
  between := by
    intro i h
    have w := (r.seed i (by omega)).correction.inserted best
    exact w ▸ below (extend_prior (r.sorted i h))
  unused := by
    intro i h
    let S := prior order (r.atArm (i+1))
    have x : arm (r.byArm i) ∈ Submodule.span F (arm '' S) :=
      Submodule.subset_span ⟨_,prior_mono (r.sorted i h).le (r.seed i (by omega)).old.old,rfl⟩
    have y : arm (r.byArm (i+1)) ∈ Submodule.span F (arm '' S) :=
      Submodule.subset_span ⟨_,(r.seed _ h).old.old,rfl⟩
    exact choice_in x y m (lt_irrefl (order (r.atArm (i+1))))
  changes := by
    intro i h t k
    have f := (r.seed (i+1) h).old
    have b := r.sorted i h
    have u := prior_visible (r.seed _ (by omega : i < r.n)).old f
      (below (prior_mono b.le)) b q (r.changed _ h)
    apply f.live
    simpa using (G (r.atArm (i+1))).initial.add_mem k
      ((G (r.atArm (i+1))).initial.smul_mem t u)

def enclose (q : Function.Injective order)
    (best : Top A start (stem p) o stem v better a)
    (m : Heavy.Arms o p stem v arm)
    {j L : ℕ} (b : j < r.n)
    (l : order (r.atArm (j-1)) < order i)
    (u : order i ≤ order (r.atArm j))
    (x : L + 2 ≤ j+1) (y : L + 1 + j ≤ r.n) :
    (G i).Enclosed L where
  run := r.run q best m
  j := j
  index := b
  before := by
    have w := (r.seed (j-1) (by omega)).correction.inserted best
    exact w.ge.trans (below (extend_prior l))
  after := first (below (prior_mono u))
  left := x
  right := y

end Switches
end NR15.Flag.Pf.Tag.Setting
