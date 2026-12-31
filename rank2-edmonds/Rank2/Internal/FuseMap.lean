import Rank2.Online.Address
import Rank2.Internal.FuseTest

/-! Description of the partially updated table after a suffix of the
addresses has been visited. No disjointness hypothesis is necessary. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Fuse
open Flat Large Large.Flow Code Run
open Internal (Cost Low)
variable {m w h : ℕ} {K : Type} [Field K]
  {H : Flat m K} {R : Route m} {g : Gauge K} {c : K} {t : Ends m} {d : Change m}
  {i j : Line m} {s : Bool} {L : List (Line m)} {W : Wire}


def setOne (R : Route m) (d : Change m) (i : Line m) : Route m :=
  ⟨Function.update R.root i d.j,if d.off then R.live.erase i else R.live⟩

def piece (R : Route m) (d : Change m) (L : List (Line m)) : Route m where
  root a := if a ∈ L ∧ R.root a = d.i then d.j else R.root a
  live := if d.off then R.live.filter (fun a => ¬(a ∈ L ∧ R.root a = d.i)) else R.live

def weights (H : Flat m K) (t : Ends m) (c : K) (d : Change m) (L : List (Line m))
    (a : Line m) :=
  if a ∈ L ∧ H.root a = d.i then H.wt a * H.factor t c d else H.wt a

theorem route_eq {X Y : Route m} (hr : ∀ i, X.root i = Y.root i)
    (hl : ∀ i, i ∈ X.live ↔ i ∈ Y.live) : X = Y := by
  have he := funext hr
  have ht := Finset.ext hl
  cases X;cases Y;congr

theorem piece_nil : piece R d [] = R := by
  apply route_eq <;> intro i <;> simp [piece]

theorem piece_skip (hi : R.root i ≠ d.i) :
    piece R d (i::L) = piece R d L := by
  apply route_eq <;> intro a <;> cases ho : d.off <;> by_cases he : a = i <;> simp [piece,ho,he,hi]

theorem piece_set (hi : R.root i = d.i) :
    piece R d (i::L) = setOne (piece R d L) d i := by
  apply route_eq
  · intro a;by_cases he : a = i <;> simp [piece,setOne,he,hi]
  intro a;cases ho : d.off <;> by_cases he : a = i <;> simp [piece,setOne,ho,he,hi]

theorem piece_all :
    piece R d (Online.ordered Finset.univ) = R.move d.i d.j d.off := by
  apply route_eq <;> intro i <;> simp [piece,Route.move]

theorem weights_nil : weights H t c d [] = H.wt := by funext a; simp [weights]

theorem weights_skip (hi : H.root i ≠ d.i) :
    weights H t c d (i::L) = weights H t c d L := by
  funext a;by_cases he : a = i <;> simp [weights,he,hi]

theorem weights_set (hi : H.root i = d.i) :
    weights H t c d (i::L) =
      Function.update (weights H t c d L) i (H.wt i * H.factor t c d) := by
  funext a;by_cases he : a = i <;> simp [weights,he,hi]

theorem weights_all :
    weights H t c d (Online.ordered Finset.univ) = (H.applyChange t c d).wt := by
  funext a;simp [weights,applyChange,move]

end Rank2.Local.Fuse
