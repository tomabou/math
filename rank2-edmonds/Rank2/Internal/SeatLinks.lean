import Rank2.Internal.SeatPartner

/-! Resolve the partner array once before traversing the comparison
tree. Each occupied slot makes one coefficient and occupancy test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

variable {H : Flat q K} {h : ℕ}

abbrev LinkState (q : ℕ) (W : Wire) := Both (Flat.Weights q) W

def fillLinks (s : Layout m q) (C : Route q) :
    List (Position s) → Flow (LinkState q W) (LinkState q W) (Position s → Line m)
  | [] => ret (source s)
  | u::l =>
    (retrieve s C u).bind fun e =>
      (fillLinks s C l).map fun p => Function.update p u e.r

def matchesAt (s : Layout m q) (C : Route q) (l : List (Position s)) (u : Position s) :=
  if u ∈ l then partner s C u else source s u

theorem fillLinks_ok (s : Layout m q) (b : W K) (hv : H.Valid)
    (hc : ∀ i, height g (H.wt i) ≤ h) (l : List (Position s)) :
    Holds (fillLinks (W:=W) s H.toRoute l) (height g) (H.wt,b) (H.wt,b)
      (matchesAt s H.toRoute l) (8*l.length) h := by
  induction l with
  | nil =>
    have he : matchesAt s H.toRoute [] = source s := by funext u; simp [matchesAt]
    rw [he,fillLinks]
    exact (ret_spec ..).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons u l ih =>
    have he : matchesAt s H.toRoute (u::l) =
        Function.update (matchesAt s H.toRoute l) u (partner s H.toRoute u) := by
      funext a; by_cases ha : a = u <;> simp [matchesAt,ha]
    rw [he,fillLinks,List.length_cons]
    have hr := retrieve_ok s u b hv hc
    exact (hr.bind (f:=fun e =>
      (fillLinks s H.toRoute l).map fun p => Function.update p u e.r) (ih.map (fun p => Function.update p u (edge s H.toRoute u).r))).weaken
        (show 8+8*l.length ≤ 8*(l.length+1) by omega) (show max h h ≤ h by omega)

def links (s : Layout m q) (C : Route q) :
    Flow (LinkState q W) (LinkState q W) (List (Position s) × (Position s → Line m)) :=
  (list s).bind fun l => (fillLinks s C l).map fun p => (l,p)

theorem links_ok (s : Layout m q) (b : W K) (hv : H.Valid)
    (hc : ∀ i, height g (H.wt i) ≤ h) :
    Holds (links (W:=W) s H.toRoute) (height g) (H.wt,b) (H.wt,b)
      (positions s,partner s H.toRoute) (24*q) h := by
  have hs := list_ok g (W:=LinkState q W) (H.wt,b) s
  have hu := fillLinks_ok s b hv hc (positions s)
  have he : matchesAt s H.toRoute (positions s) = partner s H.toRoute := by
    funext a;simp [matchesAt]
  rw [he] at hu
  exact (hs.bind (f:=fun l => (fillLinks s H.toRoute l).map fun p => (l,p))
    (hu.map _)).weaken (by have := length_le s;omega) (by omega)

end Rank2.Local.Layout.Seat
