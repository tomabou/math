import NR15.Flag.StationAsk
/-! Recipe validity for a single stage, including the case of a
previous hub whose pin is read by a direct alias. -/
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


theorem at_zero (u : Lace.sub 0 ask₀ t) : t = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.2)

theorem area_eq : area D₁ ask₀ 0 = e.active false := by
  ext i
  constructor
  · rintro ⟨k,_v,u,g⟩
    exact g
  exact fun g => ⟨0,le_rfl,Nat.zero_lt_one,g⟩

include g
theorem Given.supply : Supply s uid 1 A₁ D₁ e.side 0 ask₀ := by
  constructor
  · intro i a j b _
    have p : i < 1 := mem_range.mp a
    have q : j < 1 := mem_range.mp b
    omega
  · intro i h
    change i ∈ saved (Node.list ∘ A₁) false 0 at h
    rw [saved_zero] at h
    exact ⟨(g.old _ h).1,fun _ _ => (g.old _ h).2⟩
  · intro i h
    change i ∈ saved (Node.list ∘ A₁) false (0+1) at h
    rw [saved_step,saved_zero] at h
    exact (mem_union.mp h).elim (g.left i) (g.right i)
  · exact fun _ _ => g.bound
  · intro i _
    rw [area_eq]
    exact g.pin
  · intro i _ j v p
    rw [area_eq]
    have b := g.side j v p
    exact ⟨b.1,⟨b.2.1,fun _ _ => b.2.2⟩,p⟩
  · intro i u j a p
    rw [area_eq]
    have b := g.links j a p
    exact ⟨b.1,fun _ => .direct b.2 (fun h => (h (at_zero u)).elim)⟩
  exact fun _ _ _ _ _ _ _ _ _ _ p => g.pairs _ _ _ _ _ _ p

include start step
theorem Given.window :
    Beam.Window s uid false 1 (Stroke.entry ∘ D₁) fill₁ (Stroke.pivot ∘ D₁) 0
      ask₀.1.1 :=
  ⟨(step.one start).physical.full,g.rows,le_rfl,fun _ _ => rfl⟩

end NR15.Flag.Aux.Station

