import NR15.Flag.StackPool
import NR15.Payments.Fund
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


namespace Plan
variable {r : Plan F Z} {base : Stage F → ℝ}



variable (r : Plan F Z) (E : Z → Mem ℕ)

def reserve (t : Stage F) (z : Sheet t) (u : Z) :=
  (r.d+5)*z.value r.n (r.f t) (r.p t) r.d r.D + radius t*radius t*pool (r.d+2) (E u)

def unitSize (t : Stage F) := (r.d+5)*r.B t

def stack : Loop F (Point F Z) Z :=
  { r.loop with
    potential := fun t s => r.reserve E t (sheet t s) s.data / r.unitSize t
    fuel := fun t s => (r.advance t (sheet t s) s.data).2 / r.unitSize t }

structure Checked : Prop where
  start : ∀ (t : Stage F) (V : t.Snapshot) u, Initial t V u r.n →
    r.good t (new t V) (r.initial t u) ∧ E (r.initial t u) = Stack.empty
  day : ∀ (t : Stage F) (z : Sheet t) u, r.ok t z u → z.wide →
    let out := r.advance t z u
    r.good t out.1.1 out.1.2 ∧
    ∃ q, Bill t r.n (r.f t) (r.p t) r.d r.D z out.1.1 q ∧ radius t*radius t ≤ q ∧
      out.2 + radius t*radius t*pool (r.d+2) (E out.1.2) ≤
        (r.d+5)*q + radius t*radius t*pool (r.d+2) (E u)
  still : ∀ t z u, r.ok t z u → ¬z.wide → r.advance t z u = ((z,u),0)
  finish : ∀ t z u, r.ok t z u → ¬z.wide → Ended t z.view (r.finish t u)

structure Accounted (base : Stage F → ℝ) (q : ℕ) : Prop extends r.Checked E where
  first : Paced F (fun i : Begin F r.n => Engine.packet i.t i.u)
    (fun i => r.initial i.t i.u) (fun i => base i.t * (↑(radius i.t*radius i.t*radius i.t:ℕ):ℝ))
    (fun i => i.t.limit q)
  each : Paced F (fun j : (r.stack E).Job => Engine.packet j.t j.s.data)
    (fun j => (r.advance j.t (sheet j.t j.s) j.s.data).1.2)
    (fun j => rate base j.t (r.advance j.t (sheet j.t j.s) j.s.data).2) (fun j => j.t.limit q)
  last : Paced F (fun j : (r.stack E).Final => Engine.packet j.t j.s.data)
    (fun j => r.finish j.t j.s.data) (fun j => base j.t * (↑(radius j.t*radius j.t*radius j.t:ℕ):ℝ))
    (fun j => j.t.limit q)

theorem unit_pos (t : Stage F) : 0 < r.unitSize t :=
  Nat.mul_pos (by omega) (denom_pos ..)

end Plan
end NR15.Payments

