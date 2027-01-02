import NR15.Tier.UbCells
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Page
open NR53 Front Phys Finset NR15.Petal NR15.Small.Screen Vault Classical
variable {F : Type} [Field F] [DecidableEq F] {n a k i j h q : ℕ}
  {x : Vault.Library F} {z : Cabinet F} {ι : Type*} {T : ι → ℝ}
  {A : ι → Vault.Library F}
set_option maxHeartbeats 1000000


def frame (b : Bank F) (c : Cell F) : FrameAt F :=
  (c.1,c.2.1,c.2.2.1,Small.Screen.Archive.empty F b.1.1 b.1.2.1,c.2.2.2)

def fetch (b : Bank F) (i j r : ℕ) : FrameAt F :=
  if j < ht (column b i) then frame b (read (dates b) j (list b i r).2)
  else (blankPile F).2.2 0

def which (b : Bank F) (i j : ℕ) :=
  Strips.locate (segments (column b i)) (list b i) j

def lookup (b : Bank F) (i j : ℕ) : FrameAt F := fetch b i j (which b i j)
def pile (b : Bank F) (i : ℕ) : Pile F :=
  (len (column b i),ht (column b i),lookup b i)
def full (b : Bank F) (i : ℕ) := if i < width b then pile b i else blankPile F

theorem lookup_eq (g : Good n a x z.2) (e : i < n) (j : ℕ) :
    lookup (locked x) i j =
      (Small.Screen.Archive.canon (Small.Screen.Archive.empty F n a) (z.2 i)).2.2 j := by
  have v := valid g e
  unfold lookup fetch
  change (if j < ht (column (locked x) i) then frame (locked x)
    (access (dates (locked x)) (column (locked x) i) j) else _) = _
  rw [v.depth]
  by_cases p : j < (z.2 i).2.1
  · rw [ite_eq_left p,at_index g e p]
    simp only [Small.Screen.Archive.canon,tab_in _ _ p,frame,locked_size,
      show x.1.1 = n from g.size,show x.1.2.1 = a from g.cut]
    rfl
  simp only [ite_eq_right p,Small.Screen.Archive.canon,tab_out _ _ (le_of_not_gt p)]

theorem agrees (g : Good n a x z.2) :
    full (locked x) = cap n a z := by
  funext i
  rw [full,width,locked_size,show x.1.1 = n from g.size,cap,tab]
  split
  next h =>
    have v := valid g h
    exact Prod.ext v.length (Prod.ext v.depth (funext (lookup_eq g h)))
  rfl

end NR15.Chamber.Page
