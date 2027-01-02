import NR15.Flag.Cap
import NR53.SparsePressFlight
import NR53.RestitchResumed
import NR53.FleetSide
import NR53.FleetHeight
import NR53.PrefixRounds
import NR53.QuotaSource

/-! A compression and real pivot at the current tight prices. The old
tree and observation bits are left in place until any later marking
pass. The numerical restart also constructs the orders for every
future time horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Renew
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Phase
open NR53.Substitute.Pool
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

def page (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) :=
  Branched.sheet t.rows t.pairs s.1.2.2.1.1 s.1.2.2.1.2.2 s.1.1 u s.1.2.2.1.2.1

def fresh (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) (m : Chart.Marks F) :
    Digit.Frame F :=
  ((u,s.1.2.1,Restart.resume (page t s u)),s.2.1,m)

def order (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) : RankedGrid F :=
  (Restart.grid (page t s u),Restart.rank (page t s u))

structure Allowed (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) : Prop where
  initial : Digit.Stored t.array.matrix t.charge (t.read s) s
  sums : Digit.Sums s
  changes : Tight t.array.matrix (markedCost t.charge (t.read s).marks) (t.read s).dual
    (t.read s).chosen (t.read s).live (chosen t.pairs u.1) (chosen t.rows u.2)

variable {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {m : Chart.Marks F}

theorem Allowed.stay (d : Digit.Stored t.array.matrix t.charge (t.read s) s)
    (p : Snapshot.Prepared t.array.matrix t.charge (t.read s))
    (c : Digit.Sums s) : Allowed t s s.1.1 :=
  ⟨d,c,.refl p.valid.basis⟩

theorem masks (t : Digit.Stage F) (u : Ordinary.Answer) :
    Masks u (chosen t.pairs u.1) (chosen t.rows u.2) :=
  ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩

theorem fresh_sums : Digit.Sums (fresh t s u m) :=
  Rounds.summed_after (Restart.rejoin (Restart.along (page t s u)))

theorem Allowed.supported (a : Allowed t s u) : Restart.Supported (page t s u) :=
  Restart.supported a.initial.full a.initial.ordered (masks t u) a.changes a.sums

theorem Allowed.filled (a : Allowed t s u) :
    Window.Stored (fresh t s u m).1.2.2.1.1 (order t s u).1 :=
  Restart.resumed_grid a.initial.full a.initial.ordered (masks t u) a.changes

theorem Allowed.rank (a : Allowed t s u) (M : ℕ) :
    Window.Preferred (fresh t s u m).1.2.2.1.1 (order t s u).2 M :=
  Restart.resumed_order a.initial.full a.initial.ordered (masks t u) a.changes M

theorem Allowed.branches (a : Allowed t s u) :
    Branched.branches (fresh t s u m).1.2.2.1.1 ≤ 10*Digit.width s :=
  (Restart.resumed_branches (page t s u)).trans (a.initial.full.tenfold a.initial.ordered)

set_option maxHeartbeats 1400000 in
theorem Allowed.success (a : Allowed t s u)
    (q : Chart.Tracks t.array.matrix (chosen t.pairs u.1) (chosen t.rows u.2)
      (Restart.resume (page t s u)).1 m) :
    Digit.Stored t.array.matrix t.charge (t.read (fresh t s u m)) (fresh t s u m) ∧
    Digit.height (fresh t s u m) ≤ Digit.height s ∧
    Digit.width (fresh t s u m) ≤ Digit.width s := by
  obtain ⟨_,b,c,d,e⟩ := Restart.resumes a.initial.full a.initial.ordered
    (masks t u) a.changes
  have f := Restart.Oriented.resumed a.initial.full a.initial.sides (masks t u) a.changes
  exact ⟨⟨rfl,b,c,f,q,d.trans a.initial.rows,e.trans a.initial.span⟩,d,e⟩

end NR15.Flag.Renew

