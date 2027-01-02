import NR15.Flag.OrderedRatedLeaf
import NR15.Flag.OrderedDisplayTop

/-! The terminal test sees one slot per axis. The unnamed slot at
each hub is interpreted as the axis there, with priority zero. -/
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

variable (d : H → Ledger F N L)

abbrev Cells (d : H → Ledger F N L) := Σ i, (d i).Slot
def owner (i : Cells d) : Cells d := ⟨i.1,none⟩
def rank (i : Cells d) : ℕ := place (d i.1).n i.2
def label (i : Cells d) := (d i.1).issues i.2
def shown (R : Hubs D H) (X : ∀ i, Fin (d i).n → Fin N → F) (i : Cells d) :=
  extra (axis F (R.hub i.1)) (X i.1) i.2
def coords (R : Hubs D H) := shown d R (fun i => (d i).column)
def tone (R : Hubs D H) (s : Fin N → ℤ) (i : Cells d) :=
  extra (s (R.hub i.1)) (d i.1).tint i.2
def wage (R : Hubs D H) (p : Fin N → ℤ) (i : Cells d) :=
  extra (p (R.hub i.1)) (d i.1).price i.2
def ink (R : Hubs D H) (s : Fin N → ℤ) (i : Cells d) :=
  decide (tone d R s i = 1)
def table (R : Hubs D H) (x : Cabinet F) :=
  (matrixForm (trimmed D x.1.1.1.2).form).table (coords d R)
def trial (R : Hubs D H) (x : Cabinet F) :=
  dotProductEquiv F _ (eqRow D x.1.1) ∘ coords d R

def Valid (R : Hubs D H) (x : Cabinet F) (Q : H → Tagged F (Fin N) L) :=
  ∀ i, (d i).Valid (Q i) (R.hub i) (evalAt N x.1.1.1.2) (Front.paint N x.1.1) ∧
    (d i).Ranked (Q i) (R.hub i)

/-- External numerical data consumed by the last flat flag pass. -/
abbrev Output (F : Type) := (DNS.Spine.Seed F × Mem F) × (Mem ℕ × Mem ℤ) × Mem Ids

structure Stored [Fintype H] [DecidableEq H] {m : ℕ} (d : H → Ledger F N (Fin m))
    (R : Hubs D H) (x : Cabinet F) (e : Cells d → ℕ) (u : Output F) : Prop where
  input : DNS.Spine.Stored (table d R x) (owner d) e
    (ink d R (Front.paint N x.1.1)) u.1.1
  source : ∀ i, u.1.2 (e i) = trial d R x i
  ordering : ∀ i, u.2.1.1 (e i) = rank d i
  prices : ∀ i, u.2.1.2 (e i) = wage d R (evalAt N x.1.1.1.2) i
  labels : ∀ i, DNS.Stack.Lists (u.2.2 (e i)) ((label d i).image Fin.val)

end NR15.Flag.Ordered.Crown
