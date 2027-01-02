import NR53.MerlinWitness
import NR53.MerganserFinal

/-! Local cost and a telescoping account for the old cells still available to the indexed lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Front.Archive.Wide Alarm Skew Skew.Hubs Wedge Phys.Bands
open Reserve Reserve.Strand OrderTree Front.Pulse.Journal
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : Track F} {j n m i k s l t d K C N : ℕ} {J : Issuer F}
  {g : Device F} {π : Alarm.Relay.Scan F} {R : Mem Alarm.Relay.State} {δ : ℝ}
  {p : StartCode F} {b : Forward F} {c : BoardCode F}
  {x old : Cabinet F} {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {L : Hubs D H} {P : H → FamilyOut F (Fin n)} {w : Look L x P}
  {ρ : Fin n → ℕ} {S : Finset ℕ} {base : Mem ℕ} {v : Continuation F}
  {e : Ids} {u : Reserve.Strand.Shears F} {q : Initial.Ledger F}
  {r : Mem F} {h : Mem (Pile F)} {A : PriceIndex}
variable {z : Process F} {o : Recorder F} {f : Rates.Program F} {i₀ : Visit z j}

def Visit.footprint (i : Visit z j) := i.e.1 + i.u.2.1.1

def Visit.unread (i : Visit z j) := unopened i.w z.a.start (preparedKeys z.seed z.a.start)

theorem Visit.withdraw (i : Visit z j) (o : Recorder F)
    (y : Look i.w.peel.hubs (hopBack i.x) i.w.peel.parts) :
    amount (i.proposal o) + unopened y z.a.start (preparedKeys z.seed z.a.start) ≤
      i.unread + i.w.openingRoots.card + 1 :=
  amount_bound i.history.dates.cold _ (i.listed o).1 (i.listed o).2.le y _ _

theorem Visit.withdraw_last (i : Visit z j) (o : Recorder F) :
    amount (i.proposal o) ≤ i.unread + z.a.wide + 1 :=
  last_amount i.history.dates.cold _ (i.listed o).1 (i.listed o).2.le _ _

theorem local_cost {l d v a p q m r : ℕ} (h : d ≤ a) (g : v ≤ p) (u : 1 ≤ l) :
    m+r+a + 3*l*(p+2) + (v+d+q+1) + 3*l*(d+2) + 1 ≤
      m+r+16*l*(p+a+q+1) := by
  have k : a + (v+d+q+1)+1 ≤ 2 * (p+a+q+1) := by omega
  have y := k.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ u))
  have c := Nat.mul_le_mul_left (3*l) (show (p+2)+(d+2) ≤ 4*(p+a+q+1) by omega)
  rw [Nat.mul_add (3*l),← Nat.mul_assoc (3*l) 4] at c
  rw [← Nat.mul_assoc 2] at y
  have e : 3*l*4 = 12*l := by ring
  rw [e] at c
  have f : 16*l = 2*l + 12*l + 2*l := by ring
  rw [f,Nat.add_mul _ (2*l),Nat.add_mul (2*l)]
  omega

theorem Visit.measure (i : Visit z j) (o : Recorder F) (b : Forward F) (c : BoardCode F) :
    i.work b c o ≤ z.rankCost b c j + o.queryTime z.a.wide i.x i.q.1 +
      16*logFactor z.a.wide * (i.footprint + amount (i.proposal o) + (z.record j).1 + 1) := by
  have t : (i.items o).1.1 ≤ amount (i.proposal o) := by
    have a := present_budget (i.proposal o)
    unfold Visit.items
    omega
  exact local_cost t (Nat.le_add_left i.u.2.1.1 i.e.1) (logFactor_pos z.a.wide)

end NR53.Phys.Uncut.Timeline.Track.Incremental
