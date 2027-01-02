import NR15.Root.PhaseLimit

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

structure Sound (M : Matrix (Plain I Y) (Plain I Y) F) (W U U₀ : Finset I)
    (o a c : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (R G : ℕ) (P : Pair F) : Prop
    extends Period M W U U₀ o a c rank γ id v P where
  bound : viable R G (Port.width P.1.2)
  capBase : G^5 < R → Port.width P.1.2 ≤ (via v P.2.1 P.1.1).1
  same : G^5 < R → viable R G (via v P.2.1 P.1.1).1 → Port.base P.1.2 = Port.base P.2.2

theorem changes_mono (h : Slots.Weak rank c a) (m : Slots.Weak rank a b) :
    changes c a ⊆ changes c b := by
  intro i t
  have q := (h i).resolve_left (Ne.symm (mem_changes.mp t))
  exact mem_changes.mpr fun e => (q.trans_le (rank_le m i)).ne (congrArg _ e)

variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

theorem Step.growing : (via v P.2.1 P.1.1).1 ≤ (via v P.2.1 y₁).1 := by
  rw [gap_count s₀.base.toRecord s₀.cur.toRecord s₀.lower s₀.weak,
    gap_count s₀.base.toRecord s₀.post s₀.prevs s₀.rising]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (changes_mono s₀.weak s₀.rise)))
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right s₀.after.le _))

theorem Step.same_base (s : Sound M W U U₀ o a c rank γ id v R G P)
    (m : redo (inputCheck (plea R G v P y₁)) ≠ true) :
    Port.base (outcome (plea R G v P y₁)).2.2.1.2 = Port.base P.1.2 := by
  by_cases e : G^5 < R
  · have h : viable R G (Port.width (selected (plea R G v P y₁))) := keep_iff.mp m
    rw [s₀.value_light e] at h
    exact retain_base (s.same e (h.le s₀.growing)) m
  change Port.base (chosenTable (inputCheck (plea R G v P y₁))) = _
  rw [hold_base m]
  simp only [selected,plea,compress,e,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem Step.stay (u : resetHere (inputCheck (plea R G v P y₁)) ≠ true) :
    Sound M W V U₀ o b c rank γ id v R G (outcome (plea R G v P y₁)).2.2 := by
  let x := plea R G v P y₁
  have d : (outcome x).2.2.2 = P.2 := by
    rw [outcome,printed]
    dsimp only
    rw [ite_eq_right u]; rfl
  refine ⟨s₀.hold u,width_input x,?_,?_⟩
  · intro e
    change Port.width (chosenTable (inputCheck x)) ≤ (via v (outcome x).2.2.2.1 y₁).1
    rw [d,current_width]
    split
    · exact Nat.zero_le _
    exact (s₀.value_light e).le
  intro e t
  change viable R G (via v (outcome x).2.2.2.1 y₁).1 at t
  change Port.base (chosenTable (inputCheck x)) = Port.base (outcome x).2.2.2.2
  rw [d] at t ⊢
  rw [← s₀.value_light e] at t
  have j : redo (inputCheck x) ≠ true := keep_iff.mpr t
  rw [hold_base j]
  simp only [selected,x,plea,compress,e,decide_true,ite_true]
  rfl

theorem Step.restart (u : resetHere (inputCheck (plea R G v P y₁)) = true) :
    Sound M W V V o b b rank γ id v R G (outcome (plea R G v P y₁)).2.2 := by
  let x := plea R G v P y₁
  have d : (outcome x).2.2.2 = (outcome x).2.2.1 := by
    rw [outcome,printed]
    dsimp only
    rw [ite_eq_left u]
  refine ⟨s₀.reset u,width_input x,?_,?_⟩
  · intro e
    change Port.width (chosenTable (inputCheck x)) ≤ _
    rw [current_width,ite_eq_left (show redo (inputCheck x) = true from change_replace u)]
    exact Nat.zero_le _
  intro e _
  change Port.base (outcome x).2.2.1.2 = Port.base (outcome x).2.2.2.2
  rw [d]

end NR15.Root.Board.Phase
