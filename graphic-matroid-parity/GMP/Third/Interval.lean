import GMP.Third.Stamped

/-! # Both realized columns are among the thresholds of the interval -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names UMP.HI
open GMP.Trail GMP.Shell.Meta GMP.Cost GMP.Queries GMP.Plugs Commit
open GMP.Tour.History (Data)
open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Channels
open scoped Classical Matrix

variable {n m k c i j d lane limit cap amount fee : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a}
  {W : Type} {F : Thick.Device W Data} {ask : Shelf.Get W}
  {B A : h.Bag} {T : h.Itinerary} {ℓ ℓ' : Tracks.Ledger G}
  {Z : Positions (Row n m)} {front : Front (Row n m)}
  {r w r₃ : Row n m} {e f : h.Badge}
  {sel : ℕ} {ban : Classes.Ban} {slot : Tracks.Badge}
  {tab : Classes.Table Tracks.Badge} {array : Posts.ArrayOf Tracks.Badge}
  {b : Bool} {N : ℕ} {β : Fin 2} {v : Plugs.Units}
  {L : Library} {S : Plugs.Store} {P : Tour.Points} {w₀ : W} {data : Data}
  {roll : Press.Roll W} {ids : Array ℕ} {bits : Array Bool}

attribute [local irreducible] pack

namespace Station
variable {M : h.Station F ask c cap} {y y' : h.Dated F}
variable {p u : Thick.Four} {rot rank : ℕ → ℕ}

namespace Good
variable (ok : M.Good B y) (sgn : Thick.Signed F)
include ok sgn

theorem cuts (lo : i ≤ j) (hj : j < y.ledger.time) (bound : d < k+1) (β : Fin 2)
    (lc : lane < N) (idx : Thresholds.level n lane = d) :
    ∀ x ∈ (Anchor.tokens 3 (Vault.raw (n,M.pivot y i j d β))).map (y.ledger.pos i),
      (M.day y).cuts N (k+1) i lane x := by
  have small : Anchor.Within 4 ((M.day y).marks i j lane) (Tour.room n m) := by
    rw [ok.marked idx]
    exact Vault.pair_fits (ok.pivot sgn lo hj bound 0).fits (ok.pivot sgn lo hj bound 1).fits
  have marked := Depth.Calendar.bounded (A := M.day y) (show Thresholds.level n lane < k+1
    by rw [idx]; exact bound) lc lo hj small
  intro x hx
  apply marked
  rw [ok.marked idx]
  change x ∈ (Anchor.tokens 3 (Vault.raw (n,M.pivot y i j d 0)) ++
    Anchor.tokens 3 (Vault.raw (n,M.pivot y i j d 1))).map (y.ledger.pos i)
  rw [List.map_append,List.mem_append]
  by_cases z : β = 0
  · exact .inl (z ▸ hx)
  exact .inr ((show β = 1 by omega) ▸ hx)

end Good

def axes (M : h.Station F ask c cap) (y : h.Dated F) (i : ℕ) (r : Row n m) :=
  (Anchor.tokens 3 (Vault.raw (n,M.reading y i true r))).map (y.ledger.pos i)

theorem row_data (M : h.Station F ask c cap) (y : h.Dated F) (i : ℕ) (r : Row n m) :
    (M.day y).rows i (Bag.listed h M.store r) = Vault.raw (n,M.reading y i true r) := rfl

namespace Good
variable (ok : M.Good B y) (sgn : Thick.Signed F)
include ok sgn

theorem opens (old : i ≤ y.ledger.time) (bound : d < k+1)
    (lc : lane < N) (idx : Thresholds.level n lane = d) :
    (y.route.spot i).Drift B true d ((M.day y).cuts N (k+1) i)
      lane limit (M.axes y i) := by
  apply ok.flight.whole bound old
  intro j lo hj β
  obtain ⟨Y,eq⟩ := ok.flight.step j hj
  let pick := rowOf (y.route.rows j) β (d+1)
  obtain ⟨l,lev⟩ := Y.row β (i := d+1) bound
  refine ⟨_,ok.cuts sgn lo hj bound β lc idx,?_⟩
  intro w hw
  have on := ok.flight.live (Nat.le_succ_of_le lo) hj hw.1
  have low := ok.reading sgn (b := true) old on (by simp)
  have far : h.Apart pick w := by
    rw [eq] at hw
    exact (y.route.spot j).apart_target Y β ⟨d,bound⟩ hw
  exact (Correct.meet M.lib (ok.flight.tours old) (ok.pivot sgn lo hj bound β) low
    (by rw [h.real_row]; exact lev.trans (congrArg Nat.succ hw.2.1.symm))
    (by rw [h.real_row]; exact far)).symm

end Good
end Station
end GMP.Panels.FrozenChart
