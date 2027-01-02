import NR15.Tier.NaDay
import NR15.Anchor.Tools
import NR15.Anchor.Link
import NR15.Anchor.Tint
import NR15.Ages.Opened
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks


open NR15.Flag.Macro.Migrate
open NR53.Wedge.Spin.Deferred.Ledger NR53.Branched.Rescan.Period NR15.Root.Mid NR15.Root
variable {I : Type} [Fintype I] [DecidableEq I] [NeZero n]
  {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))} {D : I → Act F n}
  {book : Binder F} {side : EntryData F} {E : Mem ℕ} {deck : Deck F}
  {g : Part F n} {w : Fin t.pairs → ℤ}


open NR15.Flag.Lookahead NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Tune
open NR15.Tenure NR15.Marks NR15.Terrain
variable {a : Design} {ℓ w₀ j₀ T₀ k₀ L₁ B₀ : ℕ} {gate : Set (Fin n) → Prop}
    {clocks₁ : Mem ℕ} {x₀ y₀ j₁ : Mem Bool} {out : Direct.Storage F}


def afterOpen (b : Port.Book F) (x : Direct.Storage F) : Port.Book F :=
  ((x.2.1,b.1.2),b.2.1,x.2.2)

def choice (y : Bunch F) (v : Mem Bool) (b : Port.Book F) : Direct.Storage F :=
  (y,v,b.2.2)

theorem view_afterOpen (x : oldMark t.pairs out.2.1 = Y)
    (e : oldMark t.pairs out.2.2.1 = Z) :
    Port.view t (afterOpen b out) = panel (t:=t) (Port.view t b) Y (Port.view t b).live Z := by
  subst Y Z; rfl

theorem seen_change (pre : Lookahead.Visible (Branched.layout task) g.shape X J)
    (eq : VisibleEq (Branched.layout task) g.shape Y K) :
    Y ∩ select T₀ X J Z = K ∩ select T₀ X J Z := by
  ext l
  simp only [mem_inter]
  by_cases e : l ∈ select T₀ X J Z
  · have a : l ∈ X ∆ J := by
      have k := select_sub e
      simpa only [change_eq] using k
    exact and_congr_left' (eq l (pre ⟨l,a,false,rfl⟩).2)
  simp [e]

theorem revealed
    (r : RunAt h i clocks task A cost₀ V.dual O D Y V.live book side j
      g deck E m)
    (value : Nested.account cost₀ V.dual Y V.live (O.due D) = 2*V.amount t.charge)
    (prep : Prepared A t.charge V)
    (pre : Lookahead.Visible (Branched.layout task) g.shape X J) :
    let U := select T₀ X J V.marks
    ∃ K, Same t V (exchange V K V.live) ∧ Prepared A t.charge (exchange V K V.live) ∧
      Y ∩ U = K ∩ U ∧
      let c := markedCost t.charge (align Y V.marks U)
      Nested.account c V.dual Y V.live (O.due D) = Nested.account c V.dual K V.live 0 := by
  obtain ⟨K₁,s,p,v,e⟩ := NR15.Anchor.exposed (V:=V) r value prep
  have read := seen_change (T₀:=T₀) (Z:=V.marks) (g:=g) pre v
  exact ⟨K₁,s,p,read,(repaint read).mpr e.symm⟩

end NR15.Anchor
