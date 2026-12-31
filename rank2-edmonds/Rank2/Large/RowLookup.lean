import Rank2.Large.Order
import Rank2.Large.View
import Rank2.Large.Ordinal

/-! Locate a group's rows in the batch by comparing their original
coordinate labels. The panel is probed only after the lookup table
has been filled, and missing rows give a total fallback. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Code Run Transfer Scheme Flow

variable {m d n N : ℕ} {J K O : Type} [Field K] [DecidableEq K]
  [Fintype O] [Online.Address O] [Fintype J] [Online.Address J] {B E : Finset (Line m)} {U : Finset J}
  {G : Finset (Fin m)} {W : Wire}

abbrev Addresses (G : Finset (Fin m)) (B : Finset (Line m)) := Line G.card → Option ↥B

def addresses (t : CompactIndex.Book G) (B : Finset (Line m)) : Flow W W (Addresses G B) :=
  everyAll (fun i => findKey (t.outer i) B) (fun _ => none)

theorem addresses_ok (t : CompactIndex.Book G) (hs : coords G ⊆ B)
    (hn : Fintype.card (Line G.card) ≤ n) (hu : Fintype.card B ≤ N) (h : K → ℕ) (y : W K) :
    Holds (addresses t B) h y y (fun i => some (orderedRow t hs i)) (n*(N*9+1)) 0 := by
  obtain ⟨z,hz,hm⟩ := everyAll_spec (P := fun i e => e = some (orderedRow t hs i))
    (fun i => ⟨_,rfl,findKey_exact B (t.outer i) (orderedRow t hs i).property h y⟩)
    (fun _ => none)
  rw [funext hz] at hm
  exact hm.weaken (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _)) le_rfl

def squareLookup (r : Addresses G B) : Code (Mat B B) (Mat (Line G.card) (Line G.card)) :=
  matrix fun i j => match r i,r j with
    | some a,some b => get .arg a b
    | _,_ => .lit false

def rowLookup (r : Addresses G B) (i : Line G.card) (j : U ⊕ E) :
    Code (BatchInput d O B E U) Scalar :=
  match r i with
  | none => .lit false
  | some k =>
    match j with
    | .inl j => get (.seq .snd (.seq .snd (.seq .snd .fst))) k j
    | .inr j => .cond (contains G j.val.1) (.lit false)
        (get (.seq .snd (.seq .snd (.seq .snd .snd))) k j)

def byAddress (t : CompactIndex.Book G) (r : Addresses G B) :
    Code (BatchInput d O B E U) (Review.Task d G.card O (U ⊕ E)) :=
  .pair (.seq .fst (getRows id t.outer))
    (.pair (.seq .snd .fst) (.pair
      (.seq (.seq .snd (.seq .snd .fst)) (squareLookup r))
      (matrix (rowLookup r))))

def localCode (G : Finset (Fin m)) (B : Finset (Line m)) :
    Code (BatchInput d O B E U) (Review.Task d G.card O (U ⊕ E)) :=
  (CompactIndex.compute G).route fun t => (addresses t B).route (byAddress t)

omit [Fintype J] [Online.Address O] [Online.Address J] in
theorem byAddress_eq (t : CompactIndex.Book G) (hs : coords G ⊆ B) :
    (byAddress t (fun i => some (orderedRow t hs i)) :
      Code (BatchInput d O B E U) (Review.Task d G.card O (U ⊕ E))) = localCodeAt t hs :=
  rfl

end Rank2.Large.Site
