import NR15.Root.MileageTotal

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

def tight (R G : ℕ) (v : View F) (P : Pair F) :=
  R ≤ G^8 → G^5 < R → (via v P.2.1 P.1.1).1 ^ 2 ≤ R

theorem tight_blank : tight R G v (opening v) := by
  intro _ _
  change (via v blank blank).1 ^ 2 ≤ R
  simp [Phase.empty]

theorem tight_out (x : Input F) (z : Port.width x.2.2.2.2 = 0) :
    tight x.1.1 x.1.2 x.2.1.1 (outcome x).2.2 := by
  let R := x.1.1
  let G := x.1.2
  intro n k
  by_cases h : resetHere (inputCheck x) = true
  · rw [outcome,printed]
    dsimp only
    rw [ite_eq_left h]
    simp [Phase.empty]
  have t : replace R G (Port.width (selected x)) ≠ true := by
    change changeBase R G (Port.width (selected x)) ≠ true at h
    simpa [replace,changeBase,early,show ¬G^8 < R from n.not_gt] using h
  have b := (keep_iff.mp t).other n
  have m : Port.width (selected x) = (via x.2.1.1 x.2.2.2.1 x.2.1.2).1 := by
    simp only [selected,compress,k,decide_true,ite_true]
    change Port.width x.2.2.2.2 + _ = _
    rw [z,zero_add]
    rfl
  rw [outcome,printed]
  dsimp only
  rw [ite_eq_right h]
  rw [m] at b
  exact b

def thin (H : Finset J) (a b : ∀ i, Y i) := (changes a b ∩ H).card

theorem thin_triangle (H : Finset J) (a b c : ∀ i, Y i) :
    thin H a c ≤ thin H a b + thin H b c := by
  have u : changes a c ∩ H ⊆ (changes a b ∩ H) ∪ (changes b c ∩ H) := by
    intro i h
    simp only [mem_inter,mem_changes,mem_union] at h ⊢
    grind
  exact (card_le_card u).trans (card_union_le ..)

theorem head_count (H : Finset J) (a b : ∀ i,Y i) :
    (changes a b).card ≤ thin H a b + (univ \ H).card := by
  have t := card_le_card (sdiff_subset_sdiff (subset_univ (changes a b)) (Subset.refl H))
  unfold thin
  have := card_inter_add_card_sdiff (changes a b) H
  omega

theorem change_triangle (a b c : ∀ i,Y i) :
    (changes a c).card ≤ (changes a b).card + (changes b c).card := by
  simpa [thin] using thin_triangle univ a b c

def rankBase (R : ℕ) (H : Finset J) := 8*((univ \ H).card:ℝ) ≤ Real.sqrt R

end NR15.Root.Board.Phase
