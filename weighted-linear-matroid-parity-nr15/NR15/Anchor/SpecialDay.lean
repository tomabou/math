import NR15.Anchor.SpecialGate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w
open NR15.Stairs.Gangway
local notation "cube₀" => radius t*radius t*radius t
local notation "port₀" => Anchor.finish p t (pitch a t s.w s.d) s.n s.y s.b

def exception_exit (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  Boundary.refresh p.pos t (Anchor.finish p t (pitch a t s.w s.d) s.n s.y s.b)

def Exceptional (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  Leaving p a t s.w s.n s.d s.y s.b ∧
  ∃ V : t.Snapshot, Boundary.Retry t V
    (Anchor.finish p t (pitch a t s.w s.d) s.n s.y s.b) a.n

theorem exception_day (g : Active a t s S₀ K) (q : (hit p a t s).1 = false)
    (u : Boundary.special t s.b = true) :
    let W := Boundary.current p.pos t (port₀)
    let v := exception_exit p a t s
    Tested p a t s (cube₀) ∧ Exceptional p a t s ∧
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) (new t W) s.y.2.2 Stack.empty (cube₀) ∧
      Boundary.Drop t (V₀) W ∧ Port.Ready t W W.live v ∧ Port.Ordered v ∧
      Port.Monochrome v ∧ Gangway.strongmono v.1.2.2.1.width W.live v := by
  obtain ⟨tested,leave,e⟩ := exception_input g q u
  have r := Anchor.special_result p.pos e
  exact ⟨tested,⟨leave,_,e⟩,Stack.Pays.special g.ok r.1 a.D (a.f R),r⟩

end NR15.Route
