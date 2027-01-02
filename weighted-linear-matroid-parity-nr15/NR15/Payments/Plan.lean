import NR15.Payments.Core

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


/-- The deterministic inputs of work and finish contain only Z and
the stage packet. Sheet and the last component of advance are ghost data. -/
structure Plan (F Z : Type) [Field F] [DecidableEq F] where
  n : ℕ
  p : Stage F → ℕ
  f : Stage F → ℕ
  d : ℕ
  D : ℕ
  initial : Stage F → Port.Data F → Z
  advance : (t : Stage F) → Sheet t → Z → (Sheet t × Z) × ℕ
  finish : Stage F → Z → Port.Data F
  good : (t : Stage F) → Sheet t → Z → Prop

namespace Plan

variable (r : Plan F Z)

structure Point (F Z : Type) [Field F] [DecidableEq F] where
  t : Stage F
  y : Sheet t
  data : Z

def sheet (t : Stage F) (s : Point F Z) : Sheet t :=
  if e : s.t = t then e ▸ s.y else new t t.first

@[simp] theorem sheet_mk (t : Stage F) (y : Sheet t) (u : Z) :
    sheet t (Point.mk t y u) = y := by simp [sheet]

def seed (t : Stage F) (u : Port.Data F) := new t (Port.view t u.2)

def ok (t : Stage F) (y : Sheet t) (u : Z) :=
  y.ok r.n (r.p t) r.d ∧ r.good t y u

def B (t : Stage F) := denom t r.n (r.f t) (r.p t) r.d r.D

def loop : Loop F (Point F Z) Z where
  pack s := s.data
  start t u := ⟨t,seed t u,r.initial t u⟩
  finish t s := r.finish t s.data
  run t s :=
    let z := r.advance t (sheet t s) s.data
    ⟨t,z.1.1,z.1.2⟩
  valid t s := s.t = t ∧ r.ok t (sheet t s) s.data
  peek t s := (sheet t s).view
  stored t s := (sheet t s).view.marks
  potential t s := (sheet t s).value r.n (r.f t) (r.p t) r.d r.D / r.B t
  fuel t s := (r.advance t (sheet t s) s.data).2 / r.B t
  factor _ := 1

structure Sound : Prop where
  start : ∀ (t : Stage F) (V : t.Snapshot) u, Initial t V u r.n →
    r.good t (new t V) (r.initial t u)
  day : ∀ (t : Stage F) (z : Sheet t) u, r.ok t z u → z.wide →
    let out := r.advance t z u
    r.good t out.1.1 out.1.2 ∧ Bill t r.n (r.f t) (r.p t) r.d r.D z out.1.1 out.2
  still : ∀ t z u, r.ok t z u → ¬z.wide → r.advance t z u = ((z,u),0)
  finish : ∀ t z u, r.ok t z u → ¬z.wide → Ended t z.view (r.finish t u)

end Plan


end NR15.Payments
