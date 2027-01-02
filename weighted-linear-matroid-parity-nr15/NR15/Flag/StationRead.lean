import NR15.Flag.StationParse
/-! Numerical and semantic results for one pulse at a set of
arbitrary trial rows. Only the currently active packet is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {B C : Node F N} {e : Stroke F N}
    {x : Lace.Source F} {Ψ : ℕ → Dual F (Fin N → F)} {Q : Mix.Reg F N}
local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "depth₀" => (depth job₀)
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "max₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "col₀" => (cols job₀)
local notation "row₀" => (rows job₀)
local notation "bound₀" => (cap job₀)
local notation "from₀" => (Lace.startAt 0 x)
local notation "to₀" => (Lace.stopAt 0 x)

variable {row col : Ids} {rec₀ : Lace.Recipe F} {G : Grid F}
local notation "A₁" => (endpoints B C)
local notation "D₁" => (once e)
local notation "fill₁" => (Beam.fill (Stroke.start ∘ D₁) (Node.chart (A₁ 1)) 1)
local notation "reg₁" => (fun t => Mix.localReg s uid (fill₁ t) (Node.list ∘ A₁) (Node.arms ∘ A₁) t)

local notation "ask₀" => (ask ((Stroke.entry e,h,l),(row,col),rec₀,G))
variable (g : Given s uid B e C l row rec₀)
    (start : Ready s B) (step : Step s uid B e C)

def width (B : Node F N) (e : Stroke F N) := #(Bundle.pool B.list false) + e.effort false

variable (simple : Mix.simple col)
    (eff : width B e ≤ r)
    (size : Replay.Room (ask ((Stroke.entry e,h,l),(row,col),rec₀,G)) r M L)

include g start step simple eff size


omit g start step simple size in
theorem width_le : Weave.limit (Node.list ∘ A₁) false (effort D₁ false) 0 1 ≤ r := by
  simpa [Weave.limit,effort,endpoints,once,width] using eff

theorem Given.paid (q : 0 < δ) (c : col.1 ≤ h) :
    Mix.internal δ ask₀ (Replay.instant δ h L M) :=
  (step.one start).trial size (g.window start step) simple (width_le eff) rfl c q

theorem Given.trace :
    Mix.Trace s uid 1 (Stroke.entry ∘ D₁) (Node.chart ∘ A₁) (Stroke.start ∘ D₁)
      (Stroke.pivot ∘ D₁) (Node.list ∘ A₁) (Node.arms ∘ A₁) (Node.base ∘ A₁)
      (effort D₁ false) (active D₁ false) e.side 0 (M+col.1) r ask₀ := by
  have a : col.1*M ≤ 1*(col.1*M) := by rw [one_mul]
  have b : (M+col.1)*h ≤ 1*((M+col.1)*h) := by rw [one_mul]
  have k := size.quota (v:=0) a b
  exact g.supply.trace (step.one start) (g.window start step) simple (width_le eff) k

theorem Given.hear
    (before : Mix.Listens (direct s uid e.start B) false Ψ col G)
    (side : Mix.Listens e.side false Ψ col G) :
    Mix.Listens (direct s uid C.chart C) false Ψ col (Lace.finalGrid ask₀) := by
  have y := g.trace start step simple eff size
  have v : Mix.Listens (reg₁ 0) false Ψ col G :=
    fun i h j v m => before i h j v (step.before start _ _ _ m)
  have z := y.listened v side
  exact fun i h j v m => z i h j v (step.after start _ _ _ m)

end NR15.Flag.Aux.Station

