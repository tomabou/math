import NR15.Flag.StationRoll
/-! Computing just the rows required for future trials does not
require an archive of the earlier packets. -/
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


def endpoints {X : Type} (a b : X) (t : ℕ) := if t = 0 then a else b
def once (e : Stroke F N) : ℕ → Stroke F N := fun _ => e
def direct (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (Z : Beam.Surface F N) (B : Node F N) : Mix.Reg F N :=
  Mix.physical s uid Z ⊔ fun c i v => i ∈ support B.list c ∧ B.arms i = v

local notation "A₁" => (endpoints B C)
local notation "D₁" => (once e)
local notation "fill₁" => (Beam.fill (Stroke.start ∘ D₁) (Node.chart (A₁ 1)) 1)
local notation "reg₁" => (fun t => Mix.localReg s uid (fill₁ t) (Node.list ∘ A₁) (Node.arms ∘ A₁) t)
variable (start : Ready s B) (step : Step s uid B e C)
include start step

theorem Step.one : Sequence s uid 1 A₁ D₁ := by
  refine ⟨start,?_⟩
  intro i l
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)]
  exact step

theorem Step.before : reg₁ 0 ≤ direct s uid e.start B := by
  have h := step.one start
  have q : (fill₁ 0).dom = e.start.dom :=
    (h.physical.final_size (Nat.zero_le 1)).trans step.phase.dom.symm
  rintro c i v (⟨j,m,rfl,w,rfl⟩|⟨m,rfl⟩)
  · have a : j ∈ e.start.dom := q ▸ m
    exact Or.inl ⟨j,a,rfl,w,((h.physical.source Nat.zero_lt_one).2 j a).2⟩
  rw [saved_zero] at m
  exact Or.inr ⟨m,((h.flags c).archived (Y:=Node.arms ∘ A₁) (i:=0) (Nat.zero_le 1) (Or.inl ⟨rfl,m⟩)).symm⟩

theorem Step.after : direct s uid C.chart C ≤ reg₁ 1 := by
  have h := step.one start
  rintro c i v (l|⟨m,rfl⟩)
  · exact Or.inl l
  exact Or.inr ⟨saved_at (X:=Node.list ∘ A₁) (i:=1) le_rfl m,
    (h.flags c).archived (Y:=Node.arms ∘ A₁) (i:=1) le_rfl (Or.inl ⟨rfl,m⟩)⟩

end NR15.Flag.Aux.Station

