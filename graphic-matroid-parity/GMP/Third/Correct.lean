import GMP.Third.Good
import GMP.Panels.Thick.Signed
import GMP.Vault.Bounds
import GMP.Console.Thick

/-! # Reading a corrected column from an earlier date -/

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

structure Correct (B : h.Bag) (b : Bool) (e : h.Badge) (p : Thick.Four) : Prop where
  live : B.sense true e.row
  result : Thick.Result B (h.socket b e) p
  signs : Cords.Uniform p.1 (decide (h.rank e.row%2 = 0)) ∧
    Cords.Uniform p.2 (decide (h.rank e.row%2 = 0))

theorem Correct.fits (ok : Correct B b e p) : Vault.Fits n m (Vault.raw (n,p)) := by
  obtain ⟨_,_,_,fresh⟩ := ok.result.fresh
  exact Cords.pair_fits (Cords.four_inside ok.result.old.bound) (Cords.four_inside fresh.bound)

theorem Correct.meet (lib : Valid h L) (tour : Tour.Realizes G B.activeAt rot rank)
    (left : Correct B false e p) (right : Correct B true f u)
    (level : h.rank e.row = h.rank f.row+1) (far : h.Apart e.row f.row) :
    Vault.meet rank (Vault.raw (n,u)) (Vault.raw (n,p)) = (B.view true).physical.A e f := by
  rw [Vault.meet_eq]
  exact (B.thick_away lib tour left.live right.live level far
    left.result right.result left.signs right.signs).symm

def reading (M : h.Station F ask c cap) (y : h.Dated F) (i : ℕ) (b : Bool)
    (r : Row n m) :=
  Vault.fixed F (M.bundle y) (h.pack.1.1,M.store) r.val b i

namespace Good

variable (ok : M.Good B y) (sgn : Thick.Signed F)
include ok sgn

theorem lookup (old : i ≤ y.ledger.time) (allow : Thick.Allowed (y.route.spot i) b e v) :
    Correct (y.route.spot i) b e
      (Vault.answer F (M.bundle y) i (Thick.request b e v)) :=
  ⟨allow.live,(M.exactAt.coordinates M.known (ok.old.2 i old) allow).2.1,
    sgn M.base M.known (ok.old.2 i old) allow M.words⟩

theorem reading (old : i ≤ y.ledger.time) (on : (y.route.spot i).sense true r)
    (shape : b = false → 0 < h.rank r) :
    Correct (y.route.spot i) b (h.token r) (M.reading y i b r) :=
  ok.lookup sgn old (v := Plugs.access ((h.pack.1.1,M.store),b,r.val))
    ⟨on,shape,h.virtual_access M.lib M.stored ((y.route.spot i).known on) b shape⟩

end Good
end Station
end GMP.Panels.FrozenChart
