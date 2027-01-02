import NR15.Flag.MixStorage
import NR15.Flag.MixTwice
/-! A two-coloured catalogue of all arm names is extended exactly
once per stage, with no rebuilding of all earlier packets at a cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {P Q : Reg F N} {a b e : Shelf}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {Z : Beam.Surface F N}
open Ordered Bundle Weave Crossing
variable {X : Mem Bundle.Packet} {Y : Lace.Vectors F N}


structure Same (a b : Shelf) : Prop where
  orderly : Orderly a
  equal : ∀ c i, member a c i ↔ member b c i

namespace Same
variable (v : Same a b)
include v

theorem size (c : Bool) (w : Orderly b) :
    (get a c).1 = (get b c).1 := by
  have u : simple (get a c) := v.orderly c
  have y : simple (get b c) := w c
  have r : Tile.names (get a c) = Tile.names (get b c) := Finset.ext (v.equal c)
  rw [← u.card,← y.card,r]

theorem records (w : Records b P) : Records a P :=
  fun c i => (v.equal c i).trans (w c i)

theorem indexed (w : Indexed b P) : Indexed a P :=
  ⟨v.records w.records,fun c i u m k h => w.aligned c i u m k ((v.equal k i).mp h)⟩

theorem add (e : Shelf) : Same (union e a) (union e b) := by
  refine ⟨union_orderly,?_⟩
  intro c i
  rw [union_mem,union_mem,v.equal]

end Same

def armShelf (X : Bundle.Packet) := Pack.shelf (0,fun _ => X)
def extendShelf (x : Shelf × Bundle.Packet) := union x.1 (armShelf x.2)
def archiveShelf (X : Mem Bundle.Packet) :=
  NR53.scan (armShelf (X 0)) (fun i a => extendShelf (a,X (i+1)))

theorem armShelf_mem (R : Bundle.Packet) :
    member (armShelf R) c i ↔ i ∈ pool R c := by
  rw [armShelf,Pack.name,saved_zero]
theorem armShelf_size (R : Bundle.Packet) :
    (get (armShelf R) c).1 ≤ Bundle.count R := by
  have h : simple (get (armShelf R) c) := classify_orderly _
  have e : Tile.names (get (armShelf R) c) = pool R c :=
    Finset.ext (fun _ => armShelf_mem R)
  rw [← h.card,e]
  exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans_eq (card_range _))

theorem extendShelf_same (v : Same a (Pack.shelf (t,X))) :
    Same (extendShelf (a,X (t+1))) (Pack.shelf (t+1,X)) := by
  refine ⟨union_orderly,?_⟩
  intro c i
  rw [extendShelf,union_mem,v.equal,Pack.name,armShelf_mem,Pack.name,saved_step,mem_union]

theorem archiveShelf_same (X : Mem Bundle.Packet) (t : ℕ) :
    Same (archiveShelf X t) (Pack.shelf (t,X)) := by
  induction t with
  | zero =>
    refine ⟨classify_orderly,?_⟩
    intro c i
    change member (armShelf (X 0)) _ _ ↔ _
    rw [armShelf_mem,Pack.name,saved_zero]
  | succ t ih => exact extendShelf_same ih

theorem paid_armShelf {g : ι → Bundle.Packet}
    (y : Budget T) (h : ∀ i, ((Bundle.count (g i)+1:ℕ):ℝ) ≤ T i) :
    Paid F g (armShelf ∘ g) T := by
  have w : Paid F g (fun i => (0,fun _ : ℕ => g i)) T :=
    ((Fixed.num 0).paid g y).pair (Fixed.var.empty.paid g y)
  apply w.seq
  apply Pack.paid_shelf y
  intro i
  simp only [Pack.effort,sum_range_one]
  exact h i

theorem paid_extendShelf {g : ι → Shelf × Bundle.Packet}
    (y : Budget T) (h : ∀ i, ((Bundle.count (g i).2+1:ℕ):ℝ) ≤ T i)
    (l : ∀ i c, ((get (g i).1 c).1:ℝ) ≤ T i) :
    Paid F g (extendShelf ∘ g) T := by
  have f := (Fixed.var (F:=F)).paid g y
  apply (f.fst.pair (f.snd.seq (paid_armShelf y h))).seq
  exact union_paid (s₁:=Prod.fst ∘ g) (s₂:=armShelf ∘ Prod.snd ∘ g) y l
    (fun i c => (Nat.cast_le.mpr ((armShelf_size _).trans (Nat.le_succ _))).trans (h i))

end NR15.Flag.Aux.Mix

