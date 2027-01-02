import NR15.Flag.Prune

/-! One stationary decision at the end of the tail. The search,
the restart after a proposed change and the compression used to start
a motion share the same bare source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Ordinary
open NR15.Flag.Renew
open Finset
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}

structure State (t : Digit.Stage F) (s : Digit.Frame F) (n : ℕ) : Prop where
  stored : Digit.Stored t.array.matrix t.charge (t.read s) s
  sums : Digit.Sums s
  small : Small s (200*n)
  prepared : Snapshot.Prepared t.array.matrix t.charge (t.read s)

structure Trimmed (t : Digit.Stage F) (s : Digit.Frame F) (n : ℕ) : Prop extends State t s n where
  simple : (t.read s).dual.Simple (t.read s).live

def answer (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (all : Bool) :=
  Oracle.solution d t s s.1.1 all
def pivot (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (all : Bool) :=
  turn t s (answer d t s all)
def finish (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (all : Bool) :=
  Prune.run t (pivot d t s all)
def hit (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (all : Bool) :=
  decide ((chosen t.rows (Prod.snd (answer d t s all))).card < (t.read s).live.card)
def freshen (t : Digit.Stage F) (s : Digit.Frame F) := turn t s s.1.1

variable {t : Digit.Stage F} {s : Digit.Frame F} {n h b : ℕ} {all : Bool}
local notation "A" => t.array.matrix
local notation "U" => t.read s
local notation "S" => Snapshot.live (t.read s)
local notation "D" => Snapshot.dual (t.read s)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read s))

theorem State.trim (q : State t s n) : Trimmed t (Prune.run t s) n :=
  ⟨⟨Prune.stored q.stored,q.sums,⟨q.small.mass,q.small.lengths⟩,Prune.prepared q.prepared⟩,Prune.simple t s⟩

theorem Trimmed.pending (q : Trimmed t s n) (a : 0 < (S).card) :
    Tail.pending U ≤ 3*(S).card := Prune.pending q.prepared q.simple a

variable (d : 0 < δ) (q : State t s n) (a : 0 < (t.read s).live.card)
include q
theorem State.stay : Allowed t s s.1.1 := .stay q.stored q.prepared q.sums

include a
theorem State.live : Oracle.Live t s s.1.1 := .stationary q.stored q.prepared q.sums a

include d
local notation "K" => (chosen t.pairs (Prod.fst (answer d t s all)))
local notation "T" => (chosen t.rows (Prod.snd (answer d t s all)))

theorem State.pass (all : Bool) : Allowed t s (answer d t s all) :=
  (q.live a).change d all

theorem State.correct (all : Bool) :
    Oracle.Correct A W D s.1.1 (answer d t s all) all (Oracle.count t s s.1.1 all) :=
  (q.live a).sound d all

theorem State.maximum (f : hit d t s all = false ∨ all = true) :
    MaxTie A W D (U).chosen S K T := by
  apply (q.correct d a all).done
  refine f.imp_left fun v => ?_
  by_contra! y
  exact Bool.noConfusion ((show hit d t s all = true from
    decide_eq_true ((q.correct d a all).shrink (Nat.pos_of_ne_zero y))).symm.trans v)

theorem State.idle (f : hit d t s all = false) :
    Exhausted A W D (U).chosen S := by
  apply (q.correct d a all).idle
  by_contra! y
  exact Bool.noConfusion ((show hit d t s all = true from
    decide_eq_true ((q.correct d a all).shrink (Nat.pos_of_ne_zero y))).symm.trans f)

theorem State.picked (all : Bool) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    State t (pivot d t s all) n :=
  ⟨(q.pass d a all).stored,fresh_sums (m:=Chart.renew (page t s (answer d t s all)) s.2.2),
    (q.pass d a all).small r p,Prune.after (q.pass d a all) q.prepared⟩

theorem State.trimmed (all : Bool) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    Trimmed t (finish d t s all) n :=
  (q.picked d a all r p).trim

theorem State.down (all : Bool) : (t.read (finish d t s all)).live ⊆ S :=
  (q.pass d a all).changes.sub

theorem State.cleared (f : hit d t s all = false ∨ all = true) :
    Snapshot.Ready A t.charge (t.read (finish d t s all)) :=
  Prune.ready (Prune.after (q.pass d a all) q.prepared) (q.maximum d a f).exhausted

omit q a in
theorem fewer (f : hit d t s all = true) :
    (t.read (finish d t s all)).live.card < (S).card := of_decide_eq_true f

omit q a in
theorem vertices (all : Bool) :
    (t.read (finish d t s all)).vertices ≤ (U).vertices :=
  Prune.smaller _ (pivot d t s all)

omit q a in
omit d in
theorem read_fresh (t : Digit.Stage F) (s : Digit.Frame F) :
    t.read (freshen t s) = t.read s := rfl

end NR15.Flag.Station

