import NR15.Flag.ReplayRotor
import NR15.Flag.MixRun
import NR15.Flag.MixBag
import NR15.Flag.MixTrace
/-! A rectangular replay certificate. The local inequalities are
shared by the single-stage trial and by all slices of a chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h K L u a b v : ℕ} {δ T : ℝ}
    {ι : Type}

open Sluice Pulse Crossing Weave
variable {x : Lace.Source F} {d : Mem (Event F)} {c : Bool}
    {N w : ℕ} {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {Z : ℕ → Beam.Surface F N} {D : Mem (Entry F)} {J : ℕ → Fin N}
    {X : Mem Ordered.Bundle.Packet} {z W : Mem ℕ}

local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "side₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "stage₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "steps₀" => (depth job₀)
local notation "bound₀" => (cap job₀)
local notation "row₀" => (Prod.fst (rows job₀))
local notation "col₀" => (Prod.fst (cols job₀))
local notation "extra₀" => (Prod.fst (Prod.fst (Prod.snd x)))


structure Quota (x : Lace.Source F) (n r u a b v L K : ℕ) : Prop where
  present : 0 < (rows x.1.1).1
  positive : 0 < cap x.1.1
  depth : 6*Sluice.depth x.1.1 ≤ cap x.1.1
  room : min (cols x.1.1).1 (rows x.1.1).1 ≤ cap x.1.1 * cap x.1.1
  limited : min (cols x.1.1).1 r ≤ cap x.1.1 * cap x.1.1
  small : (cols x.1.1).1 ≤ n
  large : (rows x.1.1).1 ≤ n
  limit : r ≤ n
  turned : ((rows x.1.1).1+Sluice.depth x.1.1+2)*(cols x.1.1).1 ≤ u*a
  asked : (cols x.1.1).1*r ≤ u*a
  heavy : n*cap x.1.1 ≤ u*b
  cash : u*a ≤ K
  logarithm : logFactor (rows x.1.1).1+2 ≤ L
  size : ((rows x.1.1).1+Sluice.depth x.1.1+2)*(Sluice.depth x.1.1+1) ≤ K
  words : Bound (cols x.1.1).1 r (Sluice.depth x.1.1) x.1.2.2 u v L K
  extra : (cols x.1.1).1*x.2.1.1 ≤ K

namespace Quota
variable (e : Quota x n r u a b v L K)
    (g : Beam.Window s uid x.1.2.1 w D Z J o x.1.1)
    (track : Weave.Track (Lace.events D) x.1.2.1 w X z W)
    (probes : Mix.simple (cols x.1.1))

include e
theorem sized : Mix.simple (cols job₀) → Rotor.Sized (tape x.1) (config x.1) n r :=
  fun h => ⟨h,e.positive,e.depth,e.limit,e.small,e.limited⟩

include g
theorem law : Sluice.Law job₀ n :=
  g.law e.present e.positive
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans e.depth)
    e.room e.small e.large

omit e in
theorem mapped (i) (h : i < steps₀) :
    ((path job₀).2 i).1 = Lace.events D (o+i) := congrArg Prod.fst (g.same i h)

include track
omit e in
theorem sound (h : Weave.limit X side₀ W o steps₀ ≤ r) : Rotor.Sound (tape x.1) r :=
  track.sound g.enough (fun _ hi => Crossing.projected (x:=x.1) (mapped (x:=x) g) hi) h

end Quota
end NR15.Flag.Aux.Replay

