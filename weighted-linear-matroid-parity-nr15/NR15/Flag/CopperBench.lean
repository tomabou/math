import NR15.Flag.CopperFee
/-! Materialize the solver request and the unmasked trial row
from one numerical input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered NR15.Root.DNS


abbrev Bench (F : Type) :=
  (Deck.Input × ℕ) × (Mem ℕ × Grid F × Mem F × ℤ) × (ℕ × ℕ) × TagTree.Array
abbrev Goods (F : Type) := Deck.Dock F × Mem F

def source (v : Bench F) := v.1.1
def hub (v : Bench F) := (Deck.row (source v) v.1.2).1.1
def parse (v : Bench F) (D : Deck.Storage) : Bar F :=
  ((Deck.desk D (hub v),Deck.priceAt D,v.2.1.1),v.2.1.2)
def bar (v : Bench F) := parse v (Deck.build (source v))
def obtainGoods (v : Bench F) (p : Pieces F) : Goods F :=
  ((v.1,(p.1,p.2.1),v.2.2),p.2.2)
def deliver (v : Bench F) := obtainGoods v (pieces (bar v))
def request (v : Bench F) := (deliver v).1
def basis (v : Bench F) := (deliver v).2

def cost (v : Bench F) :=
  Deck.length (source v) + small (bar v) + large (bar v)

theorem paid_deliver {v : ι → Bench F} (b : Budget T) (c : ∀ i, (cost (v i):ℝ) ≤ T i) :
    Paid F v (deliver ∘ v) T := by
  have h (i) : ((Deck.length (source (v i))):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (show Deck.length (source (v i)) ≤ cost (v i) by unfold cost;omega)).trans (c i)
  have k (i) : (small (bar (v i)):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (show small (bar (v i)) ≤ cost (v i) by unfold cost;omega)).trans (c i)
  have l (i) : (large (bar (v i)):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (show large (bar (v i)) ≤ cost (v i) by unfold cost;omega)).trans (c i)
  have m (i) : ((list (bar (v i))).1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (Deck.index_len _)).trans (h i)
  have u := (Fixed.var (F:=F)).paid v b
  have y : Paid F v (bar ∘ v) T :=
    (u.pair (u.fst.fst.seq (Deck.paid b h))).thenFixed
      (show Fixed F (fun z : Bench F × Deck.Storage => parse z.1 z.2) by circuit) b
  exact (u.pair (y.seq (paid_pieces b m k l))).thenFixed
    (show Fixed F (fun z : Bench F × Pieces F => obtainGoods z.1 z.2) by circuit) b

end NR15.Flag.Aux.Copper
