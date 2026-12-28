import GMP.Third.Earlier
import GMP.Correction.Feedback

/-! # The private gate and the corrected ordinary channel -/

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

open Bag (markOn_listed tagNo ListedRows)
namespace Good
variable (ok : M.Good B y) (sgn : Thick.Signed F)
  (msg : B.Inquiry true front r w sel ban)
include ok msg

omit ok msg in
theorem private_address :
    (M.requestAt y B i r w sel b).1 = (B.dispatchAt M.store r w sel b).1 := by
  simp only [requestAt,Bag.dispatchAt,Vault.convey,Cords.signal]
  split <;> rfl

include sgn
theorem rows (old : i ≤ y.ledger.time) (tags : ListedRows h M.store tab)
    (hj : j < 2*Tracks.span n) (b : Bool) :
    Depth.FitsRows (M.day y) i (tagNo h r b j)
      (Tracks.allowed (Tracks.span n) tab front ban (tagNo h r b j)) := by
  intro v hv
  obtain ⟨q,valid,rfl,_⟩ := msg.actionable tags hj hv
  rw [M.row_data]
  exact (ok.reading sgn (b := true) old
    (ok.flight.persists old (B.kept_at msg.refines valid.1)) (by simp)).fits

theorem feedback (old : i ≤ y.ledger.time) (tags : ListedRows h M.store tab)
    (hj : j < 2*Tracks.span n) (lc : tagNo h r b j < N) :
    Depth.Represents ((M.day y).cuts N (k+1) i) (tagNo h r b j) limit (M.day y) i
      (M.requestAt y B i r w sel b)
      (Tracks.allowed (Tracks.span n) tab front ban (tagNo h r b j))
      (Classes.gate (B.filterAt r w sel b).1 j (B.markOn true front r w sel)) := by
  have eq : Classes.family (tagNo h r b j) = Classes.family j :=
    Tracks.family_eq _ _ _
  rw [Depth.Represents,eq]
  split
  · next privateLane =>
    intro v valid
    obtain ⟨t,open₀,rfl,adj,flag⟩ := msg.actionable tags hj valid
    rw [private_address]
    exact msg.private_gate open₀ adj flag privateLane
  next other =>
    have family := Bool.eq_false_iff.mpr other
    cases side : (B.filterAt r w sel b).1
    · have bound : h.rank r - 1 < k+1 := by have := h.rank_bound r; omega
      have grade : h.rank r = h.rank r-1+1 := by have := msg.high; omega
      have drift := ok.opens sgn (limit := limit) old bound lc (Thresholds.lane_level hj)
      obtain ⟨f,flat,calc₀⟩ := drift.mixed msg.first msg.second grade msg.same front
        (B.purpose r w sel)
      refine ⟨f,flat,?_⟩
      intro v hv
      obtain ⟨t,open₀,rfl,adj,flag⟩ := msg.actionable tags hj hv
      have contact := ok.earlier sgn msg old open₀ adj flag side
      have low : B.ordinary true (h.rank r-1) t :=
        ⟨B.kept_at msg.refines open₀.1,by omega,(msg.passage open₀ adj flag side).1⟩
      have value := calc₀ t low
      rw [← contact] at value
      simp only [Classes.gate,family,side,↓reduceIte,markOn_listed,requestAt,Vault.convey,
        Bool.false_eq_true]
      exact value
    · apply Lift.static
      intro v _
      simp only [Classes.gate,family,side,↓reduceIte,requestAt,Vault.convey,Bool.false_eq_true]
      exact (Vault.joined (y.ledger.pos i) ((M.day y).rows i v) n).symm

end Good
end Station
end GMP.Panels.FrozenChart
