import Rank2.Internal.SeatVisit

/-! Resolve one local equation by testing its coefficient and then
the occupancy of the root slot. The coefficient test supplies the
link bit, including the convention for a zero equation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

variable {H : Flat q K} {h : ℕ}

def other (s : Layout m q) (L : Route q) (u : Position s) : Line m :=
  let r := L.root u.val
  ((s.slot r.1).getD (source s u).1,r.2)

def retrieve (s : Layout m q) (L : Route q) (u : Position s) :
    Flow (Both (Flat.Weights q) W) (Both (Flat.Weights q) W) (Ends m) :=
  let e := source s u
  test (.isZero (.atIdx .fst u.val))
    (ret ⟨e,e,false⟩)
    (test (.le (.number 1) (.number (tag (s.slot (L.root u.val).1))))
      (ret ⟨e,other s L u,true⟩) (ret ⟨e,e,true⟩))

theorem retrieve_ok (s : Layout m q) (u : Position s) (b : W K)
    (hv : H.Valid) (hc : ∀ i, height g (H.wt i) ≤ h) :
    Holds (retrieve s H.toRoute u) (height g) (H.wt,b) (H.wt,b)
      (edge s H.toRoute u) 8 h := by
  have hl : Low g h (Flat.Weights q) H.wt := hc
  have ht := Large.Tests.zero ((Cost.fst (D:=W) hl b).get u.val).run
  unfold retrieve edge partner
  by_cases he : H.wt u.val = 0
  · have ho : u.val ∉ H.live := mt (hv.nz _).mpr (not_not_intro he)
    simp only [ho,ite_false,decide_false]
    exact (test_yes (ht.yes he) (ret_spec ..)).weaken (by decide) (by omega)
  have hi := (hv.nz _).mp he
  simp only [hi,ite_true,decide_true]
  have hu := Large.Tests.num 1 (tag (s.slot (H.root u.val).1)) (height g)
    (A:=Both (Flat.Weights q) W) (H.wt,b)
  cases hs : s.slot (H.root u.val).1 with
  | none =>
    rw [hs] at hu
    exact (test_no (ht.no he) (test_no (hu.no (by simp [tag]))
      (ret_spec ..))).weaken le_rfl (show max h (max 0 0) ≤ h by omega)
  | some j =>
    rw [hs] at hu
    simp only [other,hs,Option.getD_some]
    exact (test_no (ht.no he) (test_yes (hu.yes (by simp [tag]))
      (ret_spec ..))).weaken le_rfl (show max h (max 0 0) ≤ h by omega)

end Rank2.Local.Layout.Seat
