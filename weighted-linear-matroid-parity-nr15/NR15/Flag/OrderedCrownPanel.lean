import NR15.Flag.OrderedCrownTable
import NR15.Flag.OrderedCrownValue
import NR15.Flag.OrderedCrownTrial

/-! One final colour-cross gather with labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Crown
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Q : H → Tagged F (Fin N) L} {x : Cabinet F}

variable {d : H → Ledger F N L} {X : ∀ i, Fin (d i).n → Fin N → F}
    (stack : Stacked R x P) (valid : Valid d R x Q)
    (display : ∀ i, Shadow.Shows R (evalAt N x.1.1.1.2) (Front.paint N x.1.1) i (d i) (X i))
local notation "salary" => evalAt N (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "tintAt" => Front.paint N (Prod.fst (Prod.fst x))

open NR15.Flag.Numerical
variable [Fintype H] [DecidableEq H] {e : Cells d → ℕ} {y : Panel F}

structure Panelled (d : H → Ledger F N L) (X : ∀ i, Fin (d i).n → Fin N → F)
    (R : Hubs D H) (x : Cabinet F) (e : Cells d → ℕ) (y : Panel F) : Prop where
  keys : y.Keys e univ (owner d) (ink d R (Front.paint N x.1.1))
  order : ∀ i, y.rank (e i) = rank d i
  price : ∀ i, y.wage (e i) = wage d R (evalAt N x.1.1.1.2) i
  trial : y.price = -x.1.1.2.1
  row : ∀ i, y.pivot (e i) = D.c ⬝ᵥ shown d R X i
  base : ∀ i j, ink d R (Front.paint N x.1.1) i ≠ ink d R (Front.paint N x.1.1) j →
    owner d i ≠ owner d j →
    y.base (e i) (e j) = (matrixForm D.form).val (shown d R X j) (shown d R X i)

variable (a : Panelled d X R x e y)
include stack valid display a
theorem packed :
    DNS.Spine.Stored (table d R x) (owner d) e (ink d R tintAt) y.seed := by
  refine ⟨a.keys.inj,a.keys.listed,a.keys.color,?_,a.keys.owner⟩
  intro i j
  change y.slice₄ (e i) (e j) = table d R x j i
  rw [a.keys.load]
  split
  next h => exact (mono stack valid j i h.symm).symm
  next b =>
    split
    next h => exact (clean stack display j i h.symm).symm
    next h => rw [value stack display,a.price,a.price,a.base _ _ b h,add_comm]

omit stack valid display a in
def out (y : Panel F) (tags : Mem Ids) : Output F :=
  ((y.seed,y.entry),(y.rank,y.wage),tags)

omit stack valid display a in
theorem packs {m : ℕ} {d : H → Ledger F N (Fin m)} {X : ∀ i, Fin (d i).n → Fin N → F}
    {e : Cells d → ℕ} {tags : Mem Ids} {Q : H → Tagged F (Fin N) (Fin m)}
    (stack : Stacked R x P) (valid : Valid d R x Q)
    (display : ∀ i, Shadow.Shows R (evalAt N x.1.1.1.2) (Front.paint N x.1.1) i (d i) (X i))
    (a : Panelled d X R x e y)
    (b : ∀ i, DNS.Stack.Lists (tags (e i)) ((label d i).image Fin.val)) :
    Stored d R x e (out y tags) := by
  refine ⟨packed stack valid display a,?_,a.order,a.price,b⟩
  intro i
  change y.entry (e i) = _
  rw [Panel.entry,DNS.Stack.spread_on (a.keys.member i),Panel.value,a.trial,a.price,a.row,
    source stack display]
end NR15.Flag.Ordered.Crown
