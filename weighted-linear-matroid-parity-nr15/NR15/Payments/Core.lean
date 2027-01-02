import NR15.Ages.Day
import NR15.Ages.Normalize
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}
open NR15.Ages NR15.Tenure NR15.Boundary
variable {l a w p D : ℕ} {c c' : Mem ℕ} {U : t.Snapshot}
local notation "R" => radius t
local notation "cube" => radius t * radius t * radius t


/-- What is used in the accounting proof. Only the counters and
ordinary masks are needed by the algorithm. -/
structure Sheet (t : Stage F) where
  view : t.Snapshot
  shown : Selection t.pairs
  start : ℕ
  age : ℕ
  clocks : Mem ℕ

def new (t : Stage F) (V : t.Snapshot) : Sheet t :=
  ⟨V,V.chosen,V.live.card,0,Ages.fresh⟩

def Sheet.wide (z : Sheet t) := cutoff R < z.view.live.card

def Sheet.ok (z : Sheet t) (n p d : ℕ) :=
  Period t n z.start z.age z.view ∧ Fresh p d z.clocks

def Sheet.value (z : Sheet t) (n f p d D : ℕ) :=
  worth t n f p d D z.start z.age z.clocks z.view z.shown

def Sheet.later (z : Sheet t) (W : t.Snapshot) (Y : Selection t.pairs) (c : Mem ℕ) : Sheet t :=
  ⟨W,Y,z.start,z.age+1,c⟩

theorem Sheet.opening (e : Initial t V u n) (f p d D : ℕ) :
    (new t V).ok n p d ∧ (new t V).value n f p d D = 0 := by
  refine ⟨⟨Period.start e,fun _ _ => Nat.zero_le _⟩,?_⟩
  unfold Sheet.value new
  dsimp only
  rw [Ages.zero]
  simp [stored,e.aligned,distance]

structure Bill (t : Stage F) (n f p d D : ℕ) (z y : Sheet t) (q : ℕ) : Prop where
  ok : y.ok n p d
  step : ∃ m, Next t 1 z.view z.view.marks y.view y.view.marks m ∧
    q + y.value n f p d D ≤ z.value n f p d D + denom t n f p d D * m

theorem Bill.pays {z y : Sheet t} (h : Bill t n f p d D z y q) :
    ∃ m, Next t 1 z.view z.view.marks y.view y.view.marks m ∧
    q / denom t n f p d D + y.value n f p d D / denom t n f p d D ≤
    z.value n f p d D / denom t n f p d D + m := by
  obtain ⟨m,x,a⟩ := h.step
  exact ⟨m,x,normalize (denom_pos ..) a⟩


end NR15.Payments
