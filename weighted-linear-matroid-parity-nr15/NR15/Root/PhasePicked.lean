import NR15.Root.PhaseStep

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

theorem Step.show_selected (R G : ℕ) :
    Display M W V o b rank id v (selected (plea R G v P y₁)) := by
  rw [selected]
  split
  · exact gap_visible s₀.base.toRecord s₀.post s₀.prevs s₀.rising s₀.base.display
  exact gap_visible s₀.cur.toRecord s₀.post s₀.sub s₀.rise s₀.cur.display

theorem Step.value_light (e : G^5 < R) :
    Port.width (selected (plea R G v P y₁)) = (via v P.2.1 y₁).1 := by
  simp only [selected,plea,compress,e,decide_true,ite_true]
  change Port.width P.2.2 + _ = _
  exact (congrArg (· + _) s₀.zero).trans (zero_add _)

omit s₀ in
theorem value_late (e : R ≤ G^5) :
    Port.width (selected (plea R G v P y₁)) =
      Port.width P.1.2 + (via v P.1.1 y₁).1 := by
  simp only [selected,plea,compress,e.not_gt,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem Step.realized (R G : ℕ) :
    Seen M W V o b rank γ id v (y₁,chosenTable (inputCheck (plea R G v P y₁))) := by
  have h := s₀.show_selected R G
  refine ⟨s₀.post,?_⟩
  simp only [chosenTable]
  split
  · exact s₀.post.clear h
  exact h

theorem Step.valid (t : Limit R G v) : FitAfter (plea R G v P y₁) := by
  refine ⟨s₀.post.lot_le,?_⟩
  let z := Port.width (selected (plea R G v P y₁))
  change replace R G z = true → early R G = true → Crossed R G z ∧ (lot v y₁).1 + 1 ≤ R
  intro u w
  have k : G^8 < R := of_decide_eq_true w
  have f := t.rows
  have x : G^5 < R := (Nat.pow_le_pow_right t.cap (by decide : 5 ≤ 8)).trans_lt k
  have z₀ : z ≤ R := by
    have e := gap_width s₀.base.toRecord s₀.post s₀.prevs s₀.rising
    rw [show z = _ from s₀.value_light x]
    omega
  have n : ¬ Short.useLight R G z = true := by
    rw [replace,ite_eq_left w] at u
    exact fun r => Bool.false_ne_true (by rw [r] at u; exact u)
  exact ⟨Short.Full.first (by have := t.ample; omega) t.cap k z₀ n,by
    have := s₀.post.limit; omega⟩

theorem Step.run (t : Limit R G v) (u : 0 < ε) :
    (revise F u).Runs (plea R G v P y₁) (outcome (plea R G v P y₁))
      (charge ε (plea R G v P y₁)) :=
  billed u s₀.hasActual s₀.hasSince (s₀.valid t) le_rfl

end NR15.Root.Board.Phase
