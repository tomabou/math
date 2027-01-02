import NR15.Flag.ReplayBox
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o t r h K L u a b v : ℕ} {δ T : ℝ}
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


variable (e : Quota x n r u a b v L K)
    (g : Beam.Window s uid x.1.2.1 w D Z J o x.1.1)
    (track : Weave.Track (Lace.events D) x.1.2.1 w X z W)
    (probes : Mix.simple (cols x.1.1))


variable (cost₀ : Weave.limit X x.1.2.1 W o (Sluice.depth x.1.1) ≤ r)
    (credit : Debt.value (Pulse.rule (Lace.events D)) a b o (Sluice.depth x.1.1) ≤ v)
    (q : 0 < δ)

include g track probes cost₀ credit q

variable {M H : ℕ} (p : Room x r M L)
    (c₀ : (cols x.1.1).1*M ≤ u*a) (d₀ : (M+(cols x.1.1).1)*cap x.1.1 ≤ u*b)
    (block : M*(Sluice.depth x.1.1+1) ≤ H)
    (small : (cols x.1.1).1*M ≤ H)
    (owed : u*v ≤ H)
    (fund : fee δ (cap x.1.1) L H ≤ T)
include p c₀ d₀ block small owed fund
theorem Room.sharp : Mix.internal δ x T := by
  have e := p.quota (v:=v) c₀ d₀
  have w : Bound col₀ r steps₀ stage₀ u v L H :=
    ⟨e.words.length,e.words.work,p.tests,
      (Nat.mul_le_mul_right _ p.length).trans block,
      (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans p.length)).trans small,owed⟩
  have z := e.sized probes
  refine ⟨⟨Lace.events D,o,M+col₀,r,u,a,b,v,e.law g,Quota.sound (x:=x) g track cost₀,z,
    Quota.mapped (x:=x) g,e.turned,e.asked,e.heavy,credit,?_,?_⟩,?_⟩
  · have l := (Nat.mul_le_mul_right _ p.height).trans block
    have y := (Nat.mul_le_mul_left _ p.height).trans small
    rw [Nat.mul_comm] at y
    exact (ray q e.logarithm l y owed).trans fund
  · exact (rotor q (tape x.1) (config x.1) w z.cap z.limited).trans fund
  rw [← Nat.cast_mul]
  exact (fee_ge q e.positive w.pos ((Nat.mul_le_mul_left _ p.extra).trans small)).trans fund

end NR15.Flag.Aux.Replay

