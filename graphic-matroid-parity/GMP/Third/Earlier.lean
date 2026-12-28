import GMP.Third.Interval
import GMP.Console.Selection

/-! # The column selected by the current ledger at an earlier opening -/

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

noncomputable def chosen (M : h.Station F ask c cap) (y : h.Dated F) (B : h.Bag)
    (i : ℕ) (r w : Row n m) (sel : ℕ) :=
  Vault.choose (n,B.purpose r w sel,Vault.raw (n,M.reading y i false r),
    Vault.raw (n,M.reading y i false w))

noncomputable def requestAt (M : h.Station F ask c cap) (y : h.Dated F) (B : h.Bag)
    (i : ℕ) (r w : Row n m) (sel : ℕ) (b : Bool) :=
  Vault.convey (n,B.filterAt r w sel b,M.chosen y B i r w sel)

open Bag (markOn_listed tagNo ListedRows)
namespace Good
variable (ok : M.Good B y) (sgn : Thick.Signed F)
  (msg : B.Inquiry true front r w sel ban)
include ok msg

theorem response (hj : j < 2*Tracks.span n) (i : ℕ) (b : Bool) :
    Vault.response (M.files y) i (tagNo h r b j) (B.inquiry true r w sel ban) =
      M.requestAt y B i r w sel b := by
  have select : Console.select (Console.sheet (M.files y).1.1.2.2.2,
      (M.files y).2.2.2.1,tagNo h r b j,B.inquiry true r w sel ban) = B.channel r w sel b :=
    msg.ledger_selection ok.localAt.2.2.2 hj b
  rw [Vault.response_eq]
  rw [select]
  rfl

include sgn
theorem within (old : i ≤ y.ledger.time) (b : Bool) :
    Depth.Fits n m (Bounds.length n m) (M.requestAt y B i r w sel b) := by
  obtain ⟨l,u⟩ := msg.budget b
  have left := ok.reading sgn (b := false) old (ok.flight.persists old msg.first)
    (fun _ => msg.high)
  have right := ok.reading sgn (b := false) old (ok.flight.persists old msg.second)
    (fun _ => msg.high.trans_eq msg.same)
  exact Vault.convey_fits l u (Vault.choose_fits left.fits right.fits _)

theorem earlier (old : i ≤ y.ledger.time)
    (valid : Posts.Permitted front ban r₃)
    (level : h.rank r = h.rank r₃+1) (side : h.suspended r₃ = b)
    (real : (B.filterAt r w sel b).1 = false) :
    Vault.totalAt (y.ledger.pos i) (Vault.raw (n,M.reading y i true r₃))
      (M.chosen y B i r w sel) =
      (y.route.spot i).pastValue true front r w (B.purpose r w sel) r₃ := by
  obtain ⟨_,left,right⟩ := msg.passage valid level side real
  have low := ok.reading sgn (b := true) old
    (ok.flight.persists old (B.kept_at msg.refines valid.1)) (by simp)
  have l (on : B.purpose r w sel ≠ 1) :=
    Correct.meet M.lib (ok.flight.tours old)
      (ok.reading sgn (b := false) old (ok.flight.persists old msg.first) (fun _ => msg.high))
      low level (left on).2
  have z (on : B.purpose r w sel ≠ 0) :=
    Correct.meet M.lib (ok.flight.tours old)
      (ok.reading sgn (b := false) old (ok.flight.persists old msg.second)
        (fun _ => msg.high.trans_eq msg.same)) low (msg.same.symm.trans level) (right on).2
  rw [chosen,Vault.chosen l z,Bag.pastValue,Dispatch.Lookup.column]
  split_ifs <;> rfl

end Good
end Station
end GMP.Panels.FrozenChart
