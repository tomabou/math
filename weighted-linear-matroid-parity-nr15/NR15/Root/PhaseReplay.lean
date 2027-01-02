import NR15.Root.PhaseLower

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

open NR15.Root.Mileage (Scale)
variable {V : Finset I} {N K₀ : ℕ} {H : Finset J}


open Carrier
variable {l₀ p₀ q₀ : ℕ} {z₀ : Notes F}
variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
  (s₁ : Sound M W U U₀ o a c rank γ id v R G P)
  (bs : Admissible rank o a (W \ U) id γ v P.1.1 P.1.2)
include s₀ s₁ bs

theorem Step.admissible :
    let r := outcome (plea R G v P y₁)
    Admissible rank o b (W \ V) id γ v y₁ r.2.2.1.2 := by
  intro r
  change Admissible rank o b (W \ V) id γ v y₁
    (chosenTable (inputCheck (plea R G v P y₁)))
  by_cases h : redo (inputCheck (plea R G v P y₁)) = true
  · rw [chosenTable,ite_eq_left h]
    exact s₀.post.rebuilt (s₀.show_selected R G)
  exact s₀.cur.next_base s₀.post s₀.sub s₀.rise bs (s₀.same_base s₁ h)

theorem Step.refill (w : Filed rank o a (W \ U) id γ v z₀ P.1.2 N l₀ p₀ q₀) :
    let r := outcome (plea R G v P y₁)
    let d := r.2.2.1.2
    ∃ z', (fill F).Runs (Carrier.refill (capacity v) (lot v y₁) r.2.1 d z₀) z'
      (Carrier.fee (capacity v) (Port.width d) (lot v y₁) r.2.1 (TF.scale N) p₀ q₀) ∧
      z'.1 = z₀.1 ∧ Filed rank o b (W \ V) id γ v z' d N l₀ p₀ q₀ := by
  intro r d
  apply refill_done w.legal (s₀.admissible s₁ bs)
  intro h
  exact s₀.cur.next_shown s₀.sub s₀.rise w (s₀.same_base s₁ h)

end NR15.Root.Board.Phase
