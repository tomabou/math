import NR15.Flag.OrderedPitch
import NR15.Tier.FoldSurface
import NR15.Root.Enumeration

/-! Input to a hybrid root pass. Only the nonpivot columns of large
stars change coordinates. The black rectangle and every physical owner
remain in their original places. Only contacts on pairs with opposite
prices are used by the receiving algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Mixed
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {p n : ℕ}
  {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {f : Fin n → Prop} {z : Depot F} [DecidableEq H] [Fintype (Pillar R f)]

abbrev Display (F : Type) := Grid F × Mem ℕ × Mem ℤ × Mem Ids

def row (w : Display F) := w.1
def rank (w : Display F) := w.2.1
def price (w : Display F) := w.2.2.1
def labels (w : Display F) := w.2.2.2

def Raw (B : Pillar R f → Prop) (i : Fin n) :=
  ∀ j : Pillar R f, B j → R.ofAxis i = j.val → i = R.hub j.val

structure Stored (d : Pillar R f → Ledger F n (Fin p)) (B : Pillar R f → Prop)
    (z : Depot F) (θ : ∀ j, Fin (d j).n → Fin n) (v : Fin n → Fin n → F)
    (w : Display F) : Prop where
  bij : ∀ j, B j → Function.Injective (θ j)
  own : ∀ j, B j → ∀ a, R.ofAxis (θ j a) = j.val ∧ θ j a ≠ R.hub j.val
  cover : ∀ j, B j → ∀ i, R.ofAxis i = j.val → i ≠ R.hub j.val → ∃ a, θ j a = i
  color : ∀ j, B j → ∀ a, tint z (θ j a) = decide ((d j).tint a = 1)
  vector : ∀ j, B j → ∀ a, v (θ j a) = (d j).column a
  order : ∀ j, B j → ∀ a, rank w (θ j a).val = Row.order d j (some a)
  wage : ∀ j, B j → ∀ a, price w (θ j a).val = (d j).price a
  marks : ∀ j, B j → ∀ a, DNS.Stack.Lists (labels w (θ j a).val)
    (((d j).marks a).image Fin.val)
  raw : ∀ i, Raw B i → v i = axis F i ∧ rank w i.val = 0 ∧ price w i.val = z.1.1.2 i.val
  matrix : ∀ i j : Fin n, price w i.val + price w j.val = 0 →
    Fold.edgeAt (Bands.Level.count (Branched.start z 0)) (row w) i.val j.val =
      (matrixForm D.form).val (v i) (v j)

end NR15.Flag.Ordered.Mixed


