import Rank2.Internal.Records

/-! Physical representation of the growth loop. Apart from two
ledgers, only the schedules and the selected parents are stored. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Transfer Pencil Surface
open Bridge (Twin Limit spike Side)
open Cut (AddrV)

abbrev Setup (d m : ℕ) := Both (Point d) (Both (AddrV m) (Both (Point m) (Layout m)))
abbrev Pair (m L : ℕ) := Both (Side m L) (Side m L)
abbrev Buffer (d m L : ℕ) := Both (Setup d m) (Both (Plan.WireP m) (Pair m L))

variable {m d L b h j : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C S R : Mid m K} {c : Fin m → K} {z : Fin d → K} {W : Cells m K}
    {k r : Fin m} {Y : Twin m L K} {T : Ticket m} {f : Parents m} {n : Count}
    {D : Wire} {X : D K} {P : Code D (Buffer d m L)}

def setup (z : Fin d → K) (k : Fin m) (c : Fin m → K) : Setup d m K :=
  (z,k,c,vector)

def pair (Y : Twin m L K) : Pair m L K :=
  ((Y.u,Y.D.pack),(Y.v,Y.E.pack))

def pack (z : Fin d → K) (k : Fin m) (c : Fin m → K) (T : Ticket m)
    (f : Parents m) (Y : Twin m L K) : Buffer d m L K :=
  (setup z k c,Plan.pack k T f,pair Y)

structure Good (g : Gauge K) (b h j : ℕ) (z : Fin d → K) (k : Fin m) (c : Fin m → K)
    (W : Cells m K) (T : Ticket m) (f : Parents m) (n : Count) (A C : Mid m K)
    (Y : Twin m L K) (S R : Mid m K) : Prop where
  records : Records g b h j A C c k Y S R
  alphabet : Stage.Alphabet g b z
  live : AllLive (advance A S) k
  pace : Pace W (face (advance A S) k) (leaves k) T f n

def grid (P : Code D (Buffer d m L)) := (P.seq .fst).seq .fst
def site (P : Code D (Buffer d m L)) := ((P.seq .fst).seq .snd).seq .fst
def coeff (P : Code D (Buffer d m L)) := (((P.seq .fst).seq .snd).seq .snd).seq .fst
def scheme (P : Code D (Buffer d m L)) := (P.seq .snd).seq .fst
def layout (P : Code D (Buffer d m L)) := (((P.seq .fst).seq .snd).seq .snd).seq .snd
def page (P : Code D (Buffer d m L)) := (P.seq .snd).seq .snd
def raw (P : Code D (Buffer d m L)) := (page P).seq .fst
def upper (P : Code D (Buffer d m L)) := (page P).seq .snd
def pos (P : Code D (Buffer d m L)) := (raw P).seq .fst
def rows (P : Code D (Buffer d m L)) := (upper P).seq .snd
def left (P : Code D (Buffer d m L)) :=
  Radar.pending (Book.read (rows P)) (layout P)
def right (P : Code D (Buffer d m L)) :=
  Radar.pending (Book.read ((raw P).seq .snd)) (layout P)
def reader (P : Code D (Buffer d m L)) := Reads.normalize (left P) (site P)
def desk (P : Code D (Buffer d m L)) (r : SiteAddr D m) : Radar.Desk D m :=
  ⟨left P,right P,site P,r,pos P,coeff P⟩

def readW (L : ℕ) := Code.matCost 2 2 (Book.readW L)
def readH (L j : ℕ) := Book.readH L (Book.factorH j)
def normW (L : ℕ) := Reads.normW (readW L)
def normH (L j : ℕ) := Reads.normH (readH L j)

namespace Good
variable (hg : Good g b h j z k c W T f n A C Y S R)
include hg

omit [DecidableEq K] in
theorem pair_low : Low g (Book.factorH j) (Pair m L) (pair Y) :=
  ⟨⟨fun i => (hg.records.lowU i).trans hg.records.height,hg.records.lowD⟩,
   ⟨fun i => (hg.records.lowV i).trans hg.records.height,hg.records.lowE⟩⟩

omit [DecidableEq K] in
theorem setup_low : Low g (Book.factorH j) (Setup d m) (setup z k c) := by
  have he := hg.records.sizes.1.trans hg.records.height
  exact ⟨fun i => (hg.alphabet.2 i).trans he,trivial,
    fun i => (hg.records.limits.coords i).trans he,fun _ _ => trivial⟩

omit [DecidableEq K] in
theorem low : Low g (Book.factorH j) (Buffer d m L) (pack z k c T f Y) :=
  ⟨hg.setup_low,(Plan.low g k T f).mono (Nat.zero_le _),hg.pair_low⟩

omit [DecidableEq K] in
theorem reset : Good g b h j z k c W T f n A C Y.reset S R :=
  ⟨hg.records.reset,hg.alphabet,hg.live,hg.pace⟩

variable (hp : Peek g P X (pack z k c T f Y))
include hp

theorem left_ok :
    Reads g (left P) X (block (advance A S)) (readW L) (readH L j) := by
  rw [← hg.records.middleA]
  exact Radar.pending_ok (Book.read_ok (hp.right.right.right.right.cost hg.records.lowE))
    (hp.left.right.right.right.cost (h := 0) (fun _ _ => trivial))

theorem right_ok :
    Reads g (right P) X (block (advance C R)) (readW L) (readH L j) := by
  rw [← hg.records.middleC]
  exact Radar.pending_ok (Book.read_ok (hp.right.right.left.right.cost hg.records.lowD))
    (hp.left.right.right.right.cost (h := 0) (fun _ _ => trivial))

omit hg in
theorem at_site : At g (site P) X k :=
  (hp.left.right.left.cost (h := 0) trivial).weaken (by decide) le_rfl

omit hg in
theorem scheme_ok : Peek g (scheme P) X (Plan.pack k T f) := hp.right.left

theorem reader_ok :
    Reads g (reader P) X (face (advance A S) k) (normW L) (normH L j) :=
  Reads.norm_ok (hg.left_ok hp) (at_site hp)

theorem grid_ok : Cost g (grid P) X z 0 b := hp.left.left.cost (h := b) hg.alphabet.2

theorem desk_ok {a : SiteAddr D m} (ha : At g a X r) :
    Radar.Ready g (desk P a) X (advance A S) (advance C R) k r Y.u c (readW L) (readH L j) := by
  have he := hg.records.height.trans (Book.readH_ge L _)
  exact ⟨hg.left_ok hp,hg.right_ok hp,at_site hp,ha,
    hp.right.right.left.left.cost (h := readH L j) (fun i => (hg.records.lowU i).trans he),
    hp.left.right.right.left.cost (h := readH L j)
      (fun i => (hg.records.limits.coords i).trans (hg.records.sizes.1.trans he))⟩

end Good
end Rank2.Internal.Star.Board
