import NR15.Flag.ReplayQuota
/-! The public payment premise is discharged by the scalar quota
and the actual debt of the requested subinterval. -/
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


variable (e : Quota x n r u a b v L K)
    (g : Beam.Window s uid x.1.2.1 w D Z J o x.1.1)
    (track : Weave.Track (Lace.events D) x.1.2.1 w X z W)
    (probes : Mix.simple (cols x.1.1))


variable (cost₀ : Weave.limit X x.1.2.1 W o (Sluice.depth x.1.1) ≤ r)
    (credit : Debt.value (Pulse.rule (Lace.events D)) a b o (Sluice.depth x.1.1) ≤ v)
    (q : 0 < δ) (b₀ : fee δ (cap x.1.1) L K ≤ T)

include e g track probes cost₀ credit q b₀
theorem Quota.paid : Mix.internal δ x T := by
  have y := e.sized probes
  refine ⟨⟨Lace.events D,o,n,r,u,a,b,v,e.law g,Quota.sound (x:=x) g track cost₀,y,
    Quota.mapped (x:=x) g,e.turned,e.asked,e.heavy,credit,?_,?_⟩,?_⟩
  · exact (ray q e.logarithm e.size (e.turned.trans e.cash) e.words.debt).trans b₀
  · exact (rotor q (tape x.1) (config x.1) e.words y.cap y.limited).trans b₀
  rw [← Nat.cast_mul]
  exact (fee_ge q e.positive e.words.pos e.extra).trans b₀

end NR15.Flag.Aux.Replay

