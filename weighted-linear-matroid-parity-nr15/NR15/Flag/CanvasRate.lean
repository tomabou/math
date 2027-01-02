import NR15.Flag.CanvasFrame
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} 
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {d : Issue F} {a b : Mix.Shelf} {G : Grid F}
    {Q : Mix.Reg F N} {U : Set ℕ}
local notation "cut₀" => (Prod.fst (Prod.fst d))
local notation "start₀" => (Prod.fst (Prod.snd cut₀))
local notation "len₀" => (Prod.snd (Prod.snd cut₀))
local notation "table₀" => (Prod.fst cut₀)
local notation "test₀" => (((deck d,a),b),G)
local notation "public₀" => (Mix.call test₀ c)
local notation "chart₀" => (Node.chart ∘ A)
local notation "list₀" => (Node.list ∘ A)
local notation "arms₀" => (Node.arms ∘ A)
local notation "base₀" => (Node.base ∘ A)
local notation "open₀" => (Stroke.start ∘ D)
local notation "pin₀" => (Stroke.pivot ∘ D)
local notation "data₀" => (Stroke.entry ∘ D)
local notation "tape₀" => (Lace.events data₀)
local notation "fill₀" => (Beam.fill open₀ (Node.chart (A n)) n)
local notation "height₀" => (Prod.fst (Prod.snd d))
local notation "last₀" => (start₀ + len₀)
local notation "cols₀" => (Prod.fst (Mix.get a (!c)))


namespace Cloth
variable {S α β N₀ R h₀ : ℕ} {r₀ : Bool → ℕ}

variable (σ : Scale N₀ R h₀ S L)
    (P : Model N₀ R S α r₀ a)
    (Q₁ : Local S r₀ b)
    (D₁ : Frame S h₀ L r₀ n A D d)
local notation "rate₀" => (bill S len₀ (r₀ false) α β)
local notation "valid₀" => (Weave.limit list₀ c (Station.effort D c) start₀ len₀)

include σ P
theorem Scale.cost (c : Bool) (m t : ℕ) :
    (S*r₀ c)*(m+1) ≤ bill S m (r₀ false) α t := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul σ.factor (P.large c))).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem Scale.footprint (c : Bool) (m t : ℕ) :
    (Mix.get a (!c)).1 * (S*r₀ c) ≤ bill S m (r₀ false) α t :=
  (σ.turned P c).trans (Nat.mul_le_mul_left _
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))

include Q₁ in
theorem Scale.area (c : Bool) (m t : ℕ) :
    Mix.area a b c ≤ bill S m (r₀ false) α t :=
  (Nat.mul_le_mul_left _ (Q₁.count c)).trans (σ.footprint P c m t)

include D₁
theorem Scale.plenty :
    Replay.Room public₀ valid₀ (S*r₀ c) L := by
  refine ⟨D₁.positive c,D₁.length.trans_eq D₁.height.symm,?_,D₁.rows c,D₁.limit c,?_,
    (Nat.add_le_add_right (logFactor_mono (σ.r P c)) _).trans σ.levels,D₁.levels⟩
  · exact (σ.minimal P c).trans_eq (congrArg₂ Nat.mul D₁.height.symm D₁.height.symm)
  have e : (public₀).2 = recipe (script d c) := (requested d c).list
  rw [e]
  exact ((Nat.le_add_right _ _).trans_eq (effort_eq (script d c)).symm).trans (D₁.pages c)

include Q₁
theorem Scale.terms
    (w : Debt.value (Pulse.rule tape₀) α (N₀*h₀) start₀ len₀ ≤ β) :
    Terms n A D d a b α (N₀*h₀) (Cloth.factor S) L rate₀ := by
  refine ⟨P.sorted,D₁.range,fun c => σ.area P Q₁ c _ _,?_,?_,
    Nat.mul_le_mul_left _ (w.trans (Nat.le_add_left _ _))⟩
  · intro c
    exact (D₁.pages c).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (σ.cost P c _ _))
  intro c
  refine ⟨S*r₀ c,_,le_rfl,fun G =>
    σ.plenty (c:=c) (b:=b) (G:=G) P D₁,σ.turned P c,?_,σ.cost P c _ _,σ.footprint P c _ _⟩
  rw [D₁.height]
  exact σ.side P c

end Cloth
end NR15.Flag.Aux.Station.Menu

