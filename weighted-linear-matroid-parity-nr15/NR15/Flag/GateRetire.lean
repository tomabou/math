import NR15.Flag.GateSequence

/-! The actual retirement stage. A side choice can contain arbitrarily
many real labels per arm. Only the number of nonempty side stars at
this step enters its degree estimate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F I N C H E J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {u : I → Probe F (N → F)} {l : List I} {j : J} {e : E} {n : ℕ}
  {s : Setting o stem v u E J} {A : Wedge.Form F (N → F)}

variable {L : ℕ}

structure Retirement (s : Setting o stem v u E J) (A : Wedge.Form F (N → F)) where
  choice : Choice o
  input : N → F
  index : Finset J
  coeff : J → F
  expand : input = ∑ j ∈ index, coeff j • s.column j
  old : Set J
  tests : Set E
  killed : ∀ e ∈ tests, ∀ j ∈ index, j ∈ old → ∀ a, s.responseAt A e j a = 0

namespace Retirement
variable (r : s.Retirement A)

def price := r.choice.val.card
def output := Heavy.update A s.start s.hub (used stem v r.choice) r.input
def prior := ∀ j ∈ r.index, j ∉ r.old → r.coeff j = 0
def early := ∀ e ∈ r.tests, s.row e r.output = 0
def live := ∃ e, s.row e r.output ≠ 0

theorem formula (e : E) :
    s.row e r.output = ∑ j ∈ r.index, r.coeff j * s.responseAt A e j r.choice := by
  unfold output responseAt
  rw [r.expand,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul]

theorem keep (p : r.prior) : r.early := by
  intro e h
  rw [r.formula]
  apply sum_eq_zero
  intro j m
  by_cases w : j ∈ r.old
  · rw [r.killed e h j m w,mul_zero]
  rw [p j m w,zero_mul]

structure Bracket (L : ℕ) where
  chain : s.Sequence A
  j : ℕ
  index : j < chain.n
  left : r.tests ⊆ chain.post (j-1)
  right : ∀ e ∈ chain.post j, ∀ i ∈ r.index, i ∈ r.old → ∀ a, s.responseAt A e i a = 0
  scale : L ≤ margin (j+1) (chain.n-j)

variable {r} (p : r.Bracket L) (g : s.NeutralFree A)

include p g
theorem Bracket.cheap (b : r.price < L) : r.early := by
  intro e z
  let q := p.chain.pack g
  have w := p.scale
  unfold margin at w
  have k := p.index
  have l : p.j-1 < q.n := by change p.j-1 < p.chain.n;omega
  have t := q.front l
  rw [r.formula]
  apply sum_eq_zero
  intro i _
  have v := g.degree ((q.good _ l).lower (p.left z) i) r.choice
    (by change r.price < _;omega)
  rw [v,mul_zero]

theorem Bracket.large (b : r.price < L) (w : r.live) : ¬ r.prior := by
  intro u
  obtain ⟨e,z⟩ := w
  apply z
  let q := p.chain.pack g
  have y := p.scale
  unfold margin at y
  have t := q.back (i:=p.j) p.index
  change p.chain.n - p.j - 1 ≤ _ at t
  rw [r.formula]
  apply sum_eq_zero
  intro i h
  by_cases m : i ∈ r.old
  · have v := g.degree ((q.good p.j p.index).upper (k:=i)
      (fun f a => g.vanish (p.right f a i h m)) e) r.choice
      (by change r.price < _;omega)
    rw [v,mul_zero]
  rw [u i h m,zero_mul]

end Retirement
end NR15.Flag.Pf.Tag.Setting

