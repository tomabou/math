import NR15.Tier.MixStored
import NR15.Tier.ThinApplyCost
/-! One side of the contact calculation. A single scan packs
the requested dark slots, retaining the inverse lookup. The
opposite pass requests every slot but has few external rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root

abbrev Passage (F : Type) := ((ℕ × ℕ) × Bool) × (Blend F × Mem Bool) × Grid F
namespace Passage
variable (a : Passage F)
abbrev R := a.1.1.1
abbrev D := a.1.1.2
abbrev dark := a.1.2
abbrev scene := a.2.1.1
abbrev n := Blend.n (scene a)
abbrev G := a.2.2
abbrev x (j : ℕ) := Blend.packet (scene a) j
abbrev s (j : ℕ) := Vault.saved (Blend.vault (scene a)) j
def flag (j y : ℕ) := !dark a || a.2.1.2 (axisAt (x a j) y)
def list (j : ℕ) := Stream.index (flag a j) (2*pairs (x a j))
def ticket (j : ℕ) : Thin.Apply F :=
  ((R a,D a),(x a j,s a j),((list a j).1,(list a j).2.1),G a)
def doIt (j : ℕ) := decide (0 < (list a j).1) && decide (rows (x a j) ≤ (scene a).1.2)
def compute (j : ℕ) := if doIt a j then Thin.run (ticket a j) else fun _ _ => 0
def item (j : ℕ) := ((list a j).2.2,compute a j)
def product := tab (fun _ => 0,fun _ _ => 0) (n a) (item a)
def entry (i k : ℕ) :=
  let e := scene a
  let j := Blend.owner e k
  let c := product a j
  if Blend.on e k then
    if Blend.grade e k = 0 then G a i j else c.2 i (c.1 (Blend.offset e k - 1))
  else G a i k

theorem indexed (j : ℕ) : Stream.Indexed (flag a j) (2*pairs (x a j)) (list a j) :=
  Stream.indexed _ _

theorem act {j y i : ℕ} (h : rows (x a j) ≤ (scene a).1.2)
    (c : Compact (x a j) (s a j) (2*pairs (x a j)))
    (t : i < D a) (u : y < 2*pairs (x a j)) (v : flag a j y = true) :
    (item a j).2 i ((item a j).1 y) =
      ∑ k : Axis (x a j), G a i (axisAt (x a j) (number (x a j) k).val) *
        query (x a j) (s a j) y (spot (x a j) k) := by
  obtain ⟨l,w⟩ := (indexed a j).upper y u v
  have f : doIt a j = true := Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (Nat.zero_lt_of_lt l),decide_eq_true h⟩
  dsimp only [item]
  rw [compute,ite_eq_left f]
  have d := Thin.entry (a:=ticket a j) c t l (w.trans_lt u)
  change Thin.run (ticket a j) i ((list a j).2.2 y) =
    ∑ k : Axis (x a j), G a i (axisAt (x a j) (number (x a j) k).val) *
      query (x a j) (s a j) ((list a j).2.1 ((list a j).2.2 y)) (spot (x a j) k) at d
  rwa [w] at d

end Passage

namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)

def pass (R D : ℕ) (dark : Bool) (G : Grid F) : Passage F :=
  (((R,D),dark),(b.blend α β,Blend.shades (b.blend α β)),G)

variable {R D : ℕ} {dark : Bool} {G : Grid F}

theorem x_at (i : b.J) :
    Passage.x (b.pass α β R D dark G) (key i) = Cell.skeleton (b.a.d.box i) :=
  b.a.shell α β i

theorem s_at {i : b.J} (h : b.a.Small i) :
    Passage.s (b.pass α β R D dark G) (key i) = b.a.d.data α β i :=
  b.a.saved α β h

theorem width_at (i : b.J) :
    2*pairs (Passage.x (b.pass α β R D dark G) (key i)) = (b.a.d.outcome α β i).1 := by
  rw [b.x_at]
  exact (b.a.d.extents α β i).symm

theorem slot_at (i : b.J) (y : b.Y α β i) :
    axisAt (Passage.x (b.pass α β R D dark G) (key i)) y.val = (b.slot α β i y).val := by
  rw [b.x_at]
  have f : axisAt (b.a.d.box i) (number (b.a.d.box i) (b.a.d.place α β i y)).val =
      (b.slot α β i y).val := (b.a.d.localize i).site.address _
  rw [b.a.d.place_eq] at f
  exact f

theorem flagged_slot (i : b.J) (y : b.Y α β i) :
    Passage.flag (b.pass α β R D dark G) (key i) y.val = true ↔
      (dark = true → b.shade α β (b.slot α β i y) = true) := by
  rw [Passage.flag,b.slot_at]
  change (!dark || Blend.shades (b.blend α β) (b.slot α β i y).val) = true ↔ _
  rw [Blend.shades,tab_in _ _ (show (b.slot α β i y).val < Blend.n _ from (b.slot α β i y).isLt)]
  cases dark <;> simp [shade]

end Hybrid
end NR15.Tier.Market
