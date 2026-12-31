import Rank2.Large.Order
import Rank2.Large.Blocks
import Rank2.Large.CoordBook

/-! Extracting a local test from the precomputed batch panels.
Each inherited column is set to zero if its source lies in the
current group. Other entries are direct lookups. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Code Run Transfer Scheme

variable {m a b d f l n N : ℕ} {I J K O : Type} [Field K] [Fintype O] [Online.Address O] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J]
  [DecidableEq I] [DecidableEq J] {p : Zones (Fin m)} {g : Gauge K}
  {α : Site m I J} {x : Snapshot α K}
  {B E F : Finset (Line m)} {U : Finset J} {P : Matrix (Line m) (Line m) K}
  {V : Submodule K (Line m → K)} {G : Finset (Fin m)}

def compactRow (h : coords G ⊆ B) (i : Line G.card) : B :=
  ⟨label G i,h ((in_coords ..).mpr (label_mem G i))⟩

def localTask (x : Snapshot α K) (G : Finset (Fin m)) (E : Finset (Line m))
    (U : Finset J) (P : Matrix (Line m) (Line m) K) :=
  fromCols (pick (axis K G * x.right) U) (exterior G x.center * pick Pᵀ E)

omit [Fintype O] [Online.Address I] [Online.Address J] in
theorem locate_inner (x : Snapshot α K) (h : coords G ⊆ B) (i j : Line G.card) :
    sectionM x.center B (compactRow h i) (compactRow h j) = localM G x.center i j := by
  rw [localM_eq]
  exact congrFun (congrFun (window_eq B B x.center) (compactRow h i)) (compactRow h j)

omit [Online.Address I] [Online.Address J] in
theorem locate_right (x : Snapshot α K) (h : coords G ⊆ B) (i : Line G.card) (j : U) :
    window B U x.right (compactRow h i) j = localTask x G E U P i (Sum.inl j) := by
  rw [window_eq,localTask,axis_mul]
  rfl

omit [Online.Address I] [Online.Address J] in
theorem locate_action (x : Snapshot α K) (hp : Chart P F V) (hv : Divided p V)
    (h : p.Valid a) (hg : Closed p G) (hs : coords G ⊆ B) (i : Line G.card) (j : E) :
    localTask x G E U P i (Sum.inr j) =
      if j.val.1 ∈ G then 0 else action x B E P (compactRow hs i) j := by
  have he := congrFun (exterior_column (C := x.center) hp hv h hg j.val) i
  rw [axis_mul] at he
  unfold action
  rw [axes_mul]
  by_cases hj : j.val.1 ∈ G
  · rw [ite_eq_left hj] at he ⊢
    exact he
  · rw [ite_eq_right hj] at he ⊢
    exact he

omit [Online.Address I] [Online.Address J] in
theorem Bounded.local_small (hb : Bounded x B E U P g b)
    (hp : Chart P F V) (hv : Divided p V) (h : p.Valid a) (hg : Closed p G)
    (hs : coords G ⊆ B) (hc : 2 ≤ b) :
    Small g b (localM G x.center) ∧ Small g b (localTask x G E U P) := by
  constructor
  · intro i j
    rw [← locate_inner x hs]
    exact hb.center _ _
  · rintro i (j|j)
    · rw [← locate_right x hs]
      exact hb.right _ _
    · rw [locate_action x hp hv h hg hs]
      split
      · exact (height_zero g).trans hc
      · exact hb.action _ _

abbrev BatchInput (d : ℕ) (O : Type) (B E : Finset (Line m)) (U : Finset J) :=
  Both (Mat O (Line m)) (Both (Point d) (Block B E U))

variable {L : Matrix O (Line m) K} {z : Fin d → K}

def Snapshot.input (x : Snapshot α K) (L : Matrix O (Line m) K) (z : Fin d → K)
    (B E : Finset (Line m)) (U : Finset J) (P : Matrix (Line m) (Line m) K) :
    BatchInput d O B E U K := (L,z,x.block B E U P)

def orderedRow (t : CompactIndex.Book G) (h : coords G ⊆ B) (i : Line G.card) : B :=
  ⟨t.outer i,h ((in_coords ..).mpr (t.address i.1).2)⟩

def contains {W : Wire} (G : Finset (Fin m)) (j : Fin m) : Code W Flag :=
  anyAllL (fun i : Fin m => Tests.both (.le (.number i.val) (.number j.val))
    (.le (.number j.val) (.number i.val))) (Online.ordered G)

def readEntry (t : CompactIndex.Book G) (h : coords G ⊆ B) (i : Line G.card) (j : U ⊕ E) :
    Code (BatchInput d O B E U) Scalar :=
  let r := orderedRow t h i
  match j with
  | .inl j => get (.seq .snd (.seq .snd (.seq .snd .fst))) r j
  | .inr j => .cond (contains G j.val.1) (.lit false)
      (get (.seq .snd (.seq .snd (.seq .snd .snd))) r j)

def localCodeAt (t : CompactIndex.Book G) (h : coords G ⊆ B) :
    Code (BatchInput d O B E U) (Review.Task d G.card O (U ⊕ E)) :=
  .pair (.seq .fst (getRows id t.outer))
    (.pair (.seq .snd .fst) (.pair
      (.seq (.seq .snd (.seq .snd .fst)) (getRows (orderedRow t h) (orderedRow t h)))
      (matrix (readEntry t h))))

end Rank2.Large.Site
