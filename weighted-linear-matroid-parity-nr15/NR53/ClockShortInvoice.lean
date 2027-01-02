import NR53.RelayLength

/-! Keep the potential of the full run but charge an arbitrary selection of commands. Unselected commands are charged only for any increase in future workload. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t w c : ℕ}
variable {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}
variable {b : Bool} {s₀ : Status}
open Front
variable {N : ℕ}
variable {S : Status} {board₀ : Grid F} {v₁ v₂ : ℤ}
namespace Bypass

/-! The full active-set change count is sufficient for any subset of clock calls. The additive command count is now just the number of selected calls. -/
section
variable {s : Finset ℕ} {u : Plan}

def borders (u : Plan) (ops : Mem Order) (n : ℕ) :=
  edges ops true n * width u true + edges ops false n * width u false

open Skew Skew.Hubs

theorem from_trace {y₀ : Cabinet F} {U H : Type} [Fintype U]
    {D : Skew.Family F (Fin n) U} {R : Skew.Hubs D H}
    {P₀ : H → Wedge.FamilyOut F (Fin n)}
    (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (a : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ P₀) (o : Phys.Bands.Ordered n y₀) :
    borders (boot b₀).1 ops N ≤ 144*area (boot b₀).1 :=
  Nat.le_of_add_le_add_left (t.span v a d o)

end

end Bypass

end NR53.Alarm.Relay
