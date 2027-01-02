import NR15.Payments.Sound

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

def rate (base : Stage F → ℝ) (t : Stage F) (m : ℕ) :=
  base t * (↑(radius t*radius t+m : ℕ) : ℝ)

structure Costed (r : Plan F Z) (base : Stage F → ℝ) (q : ℕ) : Prop extends r.Sound where
  first : Paced F (fun i : Begin F r.n => Engine.packet i.t i.u)
    (fun i => r.initial i.t i.u) (fun i => base i.t * (↑(radius i.t*radius i.t*radius i.t:ℕ):ℝ))
    (fun i => i.t.limit q)
  each : Paced F (fun j : r.loop.Job => Engine.packet j.t j.s.data)
    (fun j => (r.advance j.t (sheet j.t j.s) j.s.data).1.2)
    (fun j => rate base j.t (r.advance j.t (sheet j.t j.s) j.s.data).2) (fun j => j.t.limit q)
  last : Paced F (fun j : r.loop.Final => Engine.packet j.t j.s.data)
    (fun j => r.finish j.t j.s.data) (fun j => base j.t * (↑(radius j.t*radius j.t*radius j.t:ℕ):ℝ))
    (fun j => j.t.limit q)

structure Admits (r : Plan F Z) (base : Stage F → ℝ) (δ : ℝ) (k h : ℕ) : Prop where
  nn : ∀ t, 0 ≤ base t
  scale : ∀ t, base t * (2*r.B t:ℕ) ≤ k * Mid.unit δ h t

variable (e : r.Admits base δ k h)
include e

theorem whole (t : Stage F) : base t * (↑(radius t*radius t*radius t:ℕ):ℝ) ≤ k * budget δ h 0 0 t := by
  have b : 1 ≤ 2*r.B t :=
    Nat.mul_pos (by decide) (denom_pos ..)
  have u := (le_mul_of_one_le_right (e.nn t) (show (1:ℝ) ≤ ↑(2*r.B t:ℕ) from Nat.one_le_cast.mpr b)).trans (e.scale t)
  rw [budget,← mul_assoc]
  exact mul_le_mul u (Nat.cast_le.mpr (cap_basic t 0 0)) (Nat.cast_nonneg _) ((e.nn t).trans u)

theorem part (t : Stage F) (m : ℕ) : rate base t m ≤ k * fee δ h t (m/r.B t) := by
  have a := receipt (B:=r.B t) (denom_pos ..)
    (Nat.mul_pos (radius_pos t) (radius_pos t)) (e:=m)
  have u := Nat.le_mul_of_pos_left (radius t*radius t+m/r.B t) (show 0 < r.B t from denom_pos ..)
  have y : radius t*radius t+m ≤ 2*r.B t*(radius t*radius t+m/r.B t) := by
    rw [mul_assoc,two_mul]; exact Nat.add_le_add ((Nat.le_add_right ..).trans u) a
  calc
    _ ≤ base t * (↑(2*r.B t*(radius t*radius t+m/r.B t):ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr y) (e.nn _)
    _ ≤ _ := by
      rw [Nat.cast_mul,← mul_assoc,fee,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (e.scale t) (Nat.cast_nonneg _)

theorem Costed.funded (a : r.Costed base q) : r.loop.Funded δ h r.n q :=
  { a.toSound.works with
    kickoff := a.first.grow k (fun _ => whole e _)
    advance := a.each.grow k (fun _ => part e _ _)
    landing := a.last.grow k (fun _ => whole e _) }

end Plan


end NR15.Payments
