import NR15.Root.PhasePicked

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

variable {W₀ : Finset I} {P : Pair F} {y₂ : Answer} {G R k l' : ℕ}

variable {V : Finset I}
variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

omit s₀ in
theorem change_replace (p : changeBase R G k = true) : replace R G k = true := by
  obtain ⟨h,d⟩ := Bool.and_eq_true_iff.mp p
  rw [replace,ite_eq_right (by simpa using h)]
  exact d

theorem Step.hold (u : resetHere (inputCheck (plea R G v P y₁)) ≠ true) :
    Period M W V U₀ o b c rank γ id v (outcome (plea R G v P y₁)).2.2 := by
  rw [outcome,printed]
  dsimp only
  rw [ite_eq_right u]
  exact ⟨s₀.realized _ _,s₀.base,s₀.zero,s₀.prevs,s₀.rising,s₀.more.le⟩

theorem Step.reset (u : resetHere (inputCheck (plea R G v P y₁)) = true) :
    Period M W V V o b b rank γ id v (outcome (plea R G v P y₁)).2.2 := by
  rw [outcome,printed]
  dsimp only
  rw [ite_eq_left u]
  refine ⟨s₀.realized _ _,s₀.realized _ _,?_,Subset.refl _,.refl,le_rfl⟩
  have d : redo (inputCheck (plea R G v P y₁)) = true := change_replace u
  rw [chosenTable,ite_eq_left d]
  rfl

theorem Step.projection (R G : ℕ) :
    let z := outcome (plea R G v P y₁)
    Pointed (slot v id) (next o a b (V \ U)) z.1.1 ∧
    ∃ φ, Represents (slot v id) (remaining M o a U) (stock rank o a (W \ U))
      (next o a b (V \ U)) z.1.1 φ z.1.2 := by
  have p := gap_pointed s₀.cur.toRecord s₀.post s₀.sub s₀.rise
  obtain ⟨φ,z⟩ := p.number
  have f := gap_flush s₀.cur.toRecord s₀.post s₀.sub s₀.rise
  exact ⟨p,φ,z.built s₀.cur.display ((in_next s₀.rise s₀.post.fresh).trans world_sub)
    (s₀.cur.scope.sub (s₀.cur.stock a U)) f.elim.regular f.prior⟩

omit s₀ in
theorem hold_base {x : Input F} (p : redo (inputCheck x) ≠ true) :
    Port.base (chosenTable (inputCheck x)) = Port.base (selected x) := by
  rw [chosenTable,ite_eq_right p]
  rfl

omit s₀ in
theorem current_width {x : Input F} :
    Port.width (chosenTable (inputCheck x)) =
      if redo (inputCheck x) then 0 else Port.width (selected x) := by
  unfold chosenTable
  split <;> rfl

omit s₀ in
theorem retain_base (k : Port.base P.1.2 = Port.base P.2.2)
    (u : redo (inputCheck (plea R G v P y₁)) ≠ true) :
    Port.base (outcome (plea R G v P y₁)).2.2.1.2 = Port.base P.1.2 := by
  change Port.base (chosenTable (inputCheck (plea R G v P y₁))) = _
  rw [hold_base u,selected]
  split
  · exact k.symm
  rfl

end NR15.Root.Board.Phase
