import NR15.Root.MdPeriod
import NR15.Root.MdGround
import NR15.Tier.MidEntry
import NR15.Chart.Mark
open NR15.Root
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}


/-- The exposed portion of the middle state, with the current pair and singleton
masks, the price tree, the marked pairs and the two-column changes of basis. -/
abbrev Book (F : Type) := Ordinary.Answer × Digit.Tail × Mem Bool × Chart.Marks F
abbrev Data (F : Type) := (Addr × Mem Bool × Scroller F) × Book F

def take (x : Digit.Frame F) : Book F := (x.1.1,x.1.2.1,x.2)
def view (t : Stage F) (u : Book F) : t.Snapshot :=
  let e := t.a.2.2.2.1
  ⟨Substitute.Pool.chosen t.pairs u.1.1,Substitute.Pool.chosen t.rows u.1.2,
    Substitute.Pool.chosen t.pairs u.2.2.1, readTree t.rows (e,u.2.1), Forest.count (e,u.2.1)+1⟩

variable {S₀ : Selection t.rows}
structure Base (t : Stage F) (X : t.Snapshot) (S₀ : Selection t.rows)
    (u : Data F) (n : ℕ) [NeZero n] (e : Reprice.Task (Ordinary.Name t.pairs S₀) n)
    (c : Upper (Fin n)) (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (s : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  seats : Seats e X.live c s
  entire : Entire c
  shelf : Shelf.Ok u.1.2.2.1 c r ρ π τ s Q A₀ A
  stored : Pivot.Stored n c π s u.1.2.2.1.old u.1.2.2.2.1 u.1.2.2.2.2 u.1.2.2.1.board.2.1
  scene : Scene t.array.matrix (markedCost t.charge X.marks) X.dual X.chosen
    ((layout e).restrict seats.sub) c ρ π τ (signs s) Q A₀ A (LinearEquiv.refl _ _) π
  clear : Clear c π s A
  addr : Names (layout e) u.1.1
  labels : ∀ i : Fin n, u.1.1.2.1 i.val = (Recording.label e i).val
  real : ∀ i : Fin n, u.1.2.1 i.val = true ↔ i ∈ c.zone
  snapshot : view t u.2 = X
  prepared : Snapshot.Prepared t.array.matrix t.charge X
  simple : X.dual.Simple X.live
  orient : ∀ i : Fin t.pairs, s ((layout e).leg (i,false)) = true ↔ i ∈ X.chosen
  height : Fintype.card {i : Fin n // s i = true} ≤ 2*t.rows
  width : n = 2*(t.pairs+S₀.card)
  count : u.1.2.2.1.old.1 ≤ 20000*span t*logFactor (span t)^3
  levels : u.1.2.2.2.1.1 ≤ 20000*t.rows*logFactor (span t)^3



end NR15.Port
