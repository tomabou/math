import NR15.Flag.GateRun

/-! A gap between two significant output columns. At the retiring
stage a bounded number of side stars suffices either to move the true
input earlier, or to certify a full charge on that traversal. -/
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

variable [Fintype H]

structure Crossing (o : C → H) (stem : H → N) (v : C → N → F)
    (start : Dual F (N → F)) (hub : N) (arm : J → N → F)
    (A : Wedge.Form F (N → F)) where
  choice : Choice o
  vector : N → F
  index : Finset J
  coeff : J → F
  expand : vector = ∑ j ∈ index, coeff j • arm j
  old : Set J
  initial : Submodule F (N → F)
  earlier : ∀ j ∈ index, j ∈ old → ∀ a : Choice o,
    Heavy.update A start hub (used stem v a) (arm j) ∈ initial

namespace Crossing
variable (c : Crossing o stem v start hub arm A)

def evaluate := Heavy.update A start hub (used stem v c.choice) c.vector

def retirement : (direct o stem v start hub arm).Retirement A where
  choice := c.choice
  input := c.vector
  index := c.index
  coeff := c.coeff
  expand := c.expand
  old := c.old
  tests := Setting.tests c.initial
  killed := fun _ k _ h b a => k _ (c.earlier _ h b a)

theorem carry : c.retirement.early ↔ c.evaluate ∈ c.initial := by
  constructor
  · intro e
    by_contra h
    obtain ⟨f,w,u⟩ := separate h
    exact u (e f w)
  intro h _ k
  exact k _ h

theorem live : c.evaluate ≠ 0 → c.retirement.live := by
  intro u
  obtain ⟨f,_,k⟩ := separate (show c.evaluate ∉ (⊥ : Submodule F (N → F)) by simpa)
  exact ⟨f,k⟩

structure Gap (L : ℕ) where
  run : Run o stem v start hub arm A
  j : ℕ
  index : j < run.n
  before : run.post (j-1) ≤ c.initial
  after : c.initial ≤ run.post j
  left : L + 2 ≤ j+1
  right : L + 1 + j ≤ run.n

variable {c} {L : ℕ}

def Gap.bracket (g : c.Gap L) : c.retirement.Bracket L where
  chain := g.run.sequence
  j := g.j
  index := g.index
  left := fun _ a _ h => a _ (g.before h)
  right := fun _ k _ h b a => k _ (g.after (c.earlier _ h b a))
  scale := by
    change L ≤ margin (g.j+1) (g.run.n-g.j)
    unfold margin
    have x := g.left
    have y := g.right
    omega

theorem trail {hit earlier after : Prop}
    (q : (direct o stem v start hub arm).NeutralFree A)
    (p : earlier → ∀ j ∈ c.index, j ∉ c.old → c.coeff j = 0)
    (a : c.evaluate ∈ c.initial → after)
    (w : hit → c.evaluate ≠ 0) (d : hit → Nonempty (c.Gap L)) :
    Trail L c.choice.val.card hit earlier after :=
  .step c.retirement q p (a ∘ c.carry.mp) (c.live ∘ w) fun h =>
    (d h).map Gap.bracket

end Crossing
end NR15.Flag.Pf.Tag.Setting
