import NR15.Tier.FoldWhite
import NR53.WindowExit
/-! Interface of the reconstructed separation entries. At the
root a cross-group query reads the current matrix. A split
beneath the root reads the matrix recorded at that split. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open NR15.Flag.Ordered (Slice)

def edgeAt (r : ℕ) (K : Grid F) (i j : ℕ) :=
  if i < r then K i j else if j < r then 0 - K j i else 0

structure Full (n : ℕ) (x : Cabinet F) (K : Grid F) : Prop where
  outer : ∀ i j : Fin n, Level.label x i.val 0 ≠ Level.label x j.val 0 →
    edgeAt (Level.count x) K i.val j.val = NR53.Front.edge x.1.1.1.1 i.val j.val
  inner : ∀ (d : ℕ) (i j : Fin n), d < Level.depth x i.val → d < Level.depth x j.val →
    Level.label x i.val d = Level.label x j.val d →
    Level.label x i.val (d+1) ≠ Level.label x j.val (d+1) →
    edgeAt (Level.count x) K i.val j.val = Slice.inside x d i.val j.val

theorem fixed_edgeAt {X : Type} {r a b : X → ℕ} {g : X → Grid F}
    (c : Fixed F r) (w : Fixed F g) (i : Fixed F a) (j : Fixed F b) :
    Fixed F (fun x => edgeAt (r x) (g x) (a x) (b x)) :=
  (i.lt c).by_test ((w.get i).get j) ((j.lt c).by_test
    ((Fixed.lit 0).sub ((w.get j).get i)) (.lit 0))

theorem thin_slice (g : Pile F) (d : ℕ) :
    Pile.sliceAt (Uncut.thinPile g) d = Uncut.thinPile (Pile.sliceAt g d) := by
  unfold Pile.sliceAt
  split <;> rfl

theorem thin_pileAt (x : Cabinet F) (d i : ℕ) :
    Slice.pileAt (Uncut.thin x) d i = Uncut.thinPile (Slice.pileAt x d i) :=
  thin_slice _ _

theorem thin_prefix (g : Pile F) (d : ℕ) :
    Pile.prefixAt (Uncut.thinPile g) d = Pile.prefixAt g d := by
  unfold Pile.prefixAt
  split <;> rfl

theorem thin_cash (g : Pile F) (i j : ℕ) (v : ℤ) :
    Pile.cash (Uncut.thinPile g) i j v = Pile.cash g i j v := by
  rw [Pile.cash,thin_prefix]
  rfl

theorem thin_wage (x : Cabinet F) (d i : ℕ) :
    Slice.wage (Uncut.thin x) d i = Slice.wage x d i := by
  rw [Slice.wage,Slice.initial,thin_pileAt,thin_label,thin_cash]
  change Pile.cash (Uncut.thinPile (x.2 i)) i _ (x.1.1.1.2 i) - _ = _
  rw [thin_cash]
  rfl

theorem thin_scalar (x : Cabinet F) (d i : ℕ) :
    Slice.scalar (Uncut.thin x) d i = Slice.scalar x d i := by
  rw [Slice.scalar,thin_pileAt]
  rfl

theorem thin_trial (x : Cabinet F) (d i : ℕ) :
    Slice.trial (Uncut.thin x) d i = Slice.trial x d i := by
  rw [Slice.trial,thin_scalar,thin_label]
  rfl

theorem thin_length (x : Cabinet F) (d i : ℕ) :
    Slice.length (Uncut.thin x) d i = Slice.length x d i := by
  rw [Slice.length,thin_pileAt]
  rfl

end NR15.Tier.Fold
