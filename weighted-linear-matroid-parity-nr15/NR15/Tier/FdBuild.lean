import NR15.Tier.FaRecall
import NR15.Tier.FcVote
import NR15.Tier.EmServe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]

/-- Inputs to the local postorder pass. The initial names identify the leaves,
including the virtual leaves. The last matrix stores cross-block values. -/
abbrev Supply (F : Type) := (ℕ × Replace.Packet F) × Mem Bool × Mem ℕ × Mem ℤ × Grid F
abbrev Rack (F : Type) := Mem ℕ × Mem ℤ × Mem Pointer × Book F

def bare : Card := ((false,false,false),0,0,false,0)

def noPage (F : Type) [Field F] : Page F :=
  Packing.storeSeed (Packing.seed 0 0 0 (fun _ => bare) (fun _ _ => 0) (fun _ => 0)
    (fun _ => (false,0,0)))

def start (u : Supply F) : Rack F :=
  (u.2.2.1,u.2.2.2.1,tab (false,0,0) u.1.1 (fun j => (false,j,0)),fun _ => noPage F)

def pivot (u : Supply F) (t : ℕ) := (u.1.2.2.1.2 t).1
def active (u : Supply F) (t : ℕ) := (u.1.2.2.1.2 t).2.2.2.2
def time (u : Supply F) (t : ℕ) := (u.1.2.2.1.2 t).2.2.2.1
def label (u : Supply F) (t : ℕ) (r : Rack F) : Mem ℕ :=
  tab 0 u.1.1 fun i => if active u t i then pivot u t else r.1 i
def prices (u : Supply F) (t : ℕ) (r : Rack F) : Mem ℤ :=
  tab 0 u.1.1 fun i => if active u t i then
      if pivot u t = i then r.2.1 i + time u t else r.2.1 i - time u t
    else r.2.1 i
def cards (u : Supply F) (t : ℕ) (r : Rack F) : Mem Card :=
  tab bare u.1.1 fun i => ((active u t i,u.2.1 i,false),r.1 i,r.2.1 i,false,0)
def column (u : Supply F) (t : ℕ) (r : Rack F) : Mem F :=
  tab 0 u.1.1 fun i => if r.2.1 (pivot u t) = r.2.1 i then u.1.2.2.2 t i else 0
def code (u : Supply F) (t : ℕ) (r : Rack F) : Mem ℕ :=
  tab 0 u.1.1 fun i => if active u t i && u.2.1 i then r.1 i else u.1.1
def key (u : Supply F) (t : ℕ) (r : Rack F) := vote u.1.1 (code u t r)

def version (u : Supply F) (t : ℕ) (r : Rack F) :=
  Packing.storeSeed (Packing.seed u.1.1 (key u t r) (pivot u t)
    (cards u t r) u.2.2.2.2 (column u t r) r.2.2.1)

def put (u : Supply F) (t : ℕ) (r : Rack F) : Rack F :=
  (label u t r,prices u t r,store r.2.2.1 (pivot u t) (true,t,0),
    store r.2.2.2 t (version u t r))

def run (u : Supply F) := scan (start u) (put u)

theorem run_zero (u : Supply F) : run u 0 = start u := rfl
theorem run_next (u : Supply F) (t : ℕ) : run u (t+1) = put u t (run u t) := rfl

variable {u : Supply F} {t p : ℕ}
theorem entry (q : p < t) :
    (run u t).2.2.2 p = version u p (run u p) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : p = t
    · subst t;exact store_same _ _ _
    · exact (store_other _ _ e).trans (ih (by omega))

theorem stays (q : p ≤ t) :
    Set.EqOn (run u t).2.2.2 (run u p).2.2.2 {i | i < p} := by
  intro i h
  exact (entry ((show i < p from h).trans_le q)).trans (entry h).symm

end NR53.Recovery.Mid.Fir

