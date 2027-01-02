import NR15.Flag.OracleCost
import NR15.Flag.Turn

/-! One stationary query on the numerical frame. All live masks refer
to physical singleton positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Branched NR53.Packing NR53.Recovery NR53.Branched.Restitch
open NR53.Substitute.Pool NR53.Ordinary
open NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Answer} {all : Bool} {h n b : ℕ}

def opts (s : Digit.Frame F) (all : Bool) := (5*Digit.height s,0,all)
def ask (t : Digit.Stage F) (s : Digit.Frame F) (u : Answer) (all : Bool) :=
  let y := turn t s u
  requestAt y.1.2.2.1.1 y.1.2.2.2 t.rows t.pairs u (opts s all)
def slots (t : Digit.Stage F) (s : Digit.Frame F) (u : Answer) :=
  Restart.slotInput (page t s u)

structure Live (t : Digit.Stage F) (s : Digit.Frame F) (u : Answer) : Prop where
  allowed : Allowed t s u
  valid : (t.read s).valid t.array.matrix t.charge
  pos : (chosen t.rows u.2).Nonempty

theorem Live.stationary (x : Digit.Stored t.array.matrix t.charge (t.read s) s)
    (g : Snapshot.Prepared t.array.matrix t.charge (t.read s))
    (v : Digit.Sums s) (p : 0 < (t.read s).live.card) :
    Live t s s.1.1 :=
  ⟨.stay x g v,g.valid,Finset.card_pos.mp p⟩

variable (a : Live t s u)
include a
local notation "A" => t.array.matrix
set_option maxHeartbeats 750000

theorem Live.legal (all : Bool) :
    (ask t s u all).Fits A (markedCost t.charge (t.read s).marks) (t.read s).dual := by
  have j : Digit.height (turn t s u) ≤ Digit.height s := a.allowed.smaller.1
  exact a.allowed.stored.full.documented.read (opt:=opts s all) (a.valid.exchange a.allowed.changes) a.pos
    ((Nat.mul_le_mul_left 5 j).trans (Nat.le_self_pow (by decide : 12 ≠ 0) _))

theorem Live.limit (all : Bool) :
    (rack (ask t s u all).plan).r ≤ 5 * (ask t s u all).height :=
  Oracle.size (o:=opts s all) a.allowed.stored.full.documented (a.valid.exchange a.allowed.changes)

theorem Live.order (all : Bool) :
    Window.Access (ask t s u all) (slots t s u) :=
  Window.access_sheet (page t s u) _ _ _ _ (Restart.slots_fit
    a.allowed.initial.full a.allowed.initial.ordered (Renew.masks t u) a.allowed.changes)

def solution (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (u : Answer) (all : Bool) :=
  out d (ask t s u all)
def count (t : Digit.Stage F) (s : Digit.Frame F) (u : Answer) (all : Bool) :=
  gain (ask t s u all).plan

theorem Live.sound (d : 0 < δ) (all : Bool) :
    Correct A (markedCost t.charge (t.read s).marks) (t.read s).dual u (solution d t s u all) all (count t s u all) :=
  out_correct d (a.legal all)

theorem Live.change (d : 0 < δ) (all : Bool) :
    Allowed t s (solution d t s u all) :=
  ⟨a.allowed.initial,a.allowed.sums,a.allowed.changes.trans (a.sound d all).tied⟩

theorem Live.room (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n)
    (lim : h ≤ b*b) (big : all = true → h ≤ b) :
    Room h n b (ask t s u all) := by
  have g : Digit.height (turn t s u) ≤ 2*t.rows := a.allowed.stored.rows
  have w : Digit.width (turn t s u) ≤ 2*(t.pairs+t.rows) := a.allowed.stored.span
  have k := t.bounds
  exact ⟨r,p,g.trans (by omega),w.trans (by omega),a.limit all,
    Nat.pos_of_ne_zero (by intro y;rw [y] at r;omega),lim,big⟩

theorem Live.tariff (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n)
    (l : Small s (200*n)) (d : 0 < δ) :
    Slim.tariff (slots t s u).1 ≤ 17 * logFactor (200*n) := by
  have v := a.allowed.room r p l
  exact (a.allowed.billing d).tariff.trans
    ((Nat.add_le_add v.books_log v.logs).trans_eq (by ring))

end NR15.Flag.Oracle

