import NR15.Root.CarrierOn

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}

abbrev Book (F : Type) := Mem (ℕ × Wires.Result F)

def Held (C : Book F) (l a : ℕ) (y : Wires.Result F) :=
  ∃ i < l, C i = (a,y)

def Spare (C : Book F) (l n : ℕ) :=
  ∀ a y, Held C l a y → n < a ∨ a + len y ≤ n

inductive Legal (e : I → ℕ) (χ : I → Bool) (m Z : ℕ) (C : Book F) :
    ℕ → ℕ → ℕ → ℕ → Prop where
  | nil : Legal e χ m Z C 0 m 0 0
  | slide {l k p q n : ℕ} (u : Legal e χ m Z C l k p q) (d : k ≤ n) :
      Legal e χ m Z C l n p q
  | add {l k p q : ℕ} {S : Finset I} {y : Wires.Result F} {W : Flag.Sequence I F}
      (u : Legal e χ m Z C l k p q) (v : C l = (k,y))
      (b : Feeds e χ S W y) (c : Sized χ S y Z) :
      Legal e χ m Z C (l+1) (k+len y) (p+S.card) (q+(dark χ S).card)

theorem held_succ {a₀ : ℕ} {y₀ : Wires.Result F} (d : C l = (a,y)) :
    Held C (l+1) a₀ y₀ ↔ Held C l a₀ y₀ ∨ (a₀ = a ∧ y₀ = y) := by
  constructor
  · rintro ⟨i,v,w⟩
    by_cases z : i = l
    · subst i; exact .inr (Prod.mk.inj (w.symm.trans d))
    exact .inl ⟨i,by omega,w⟩
  rintro (⟨i,v,w⟩|⟨rfl,rfl⟩)
  · exact ⟨i,by omega,w⟩
  exact ⟨l,by omega,d⟩

variable (u : Legal e χ m Z C l k p q)
include u

theorem Legal.start : m ≤ k := by induction u <;> omega

theorem Legal.bounds (b : Held C l a y) : m ≤ a ∧ a + len y ≤ k := by
  induction u with
  | nil => obtain ⟨i,t,_⟩ := b; omega
  | slide _ _ ih => exact ⟨(ih b).1,le_trans (ih b).2 (by assumption)⟩
  | add u v w z ih =>
    obtain h|⟨rfl,rfl⟩ := (held_succ v).mp b
    · exact ⟨(ih h).1,(ih h).2.trans (Nat.le_add_right _ _)⟩
    exact ⟨u.start,le_rfl⟩

theorem Legal.spare (b : k ≤ n) : Spare C l n :=
  fun _ _ v => .inr ((u.bounds v).2.trans b)

theorem Legal.move {C₁ : Book F} (d : ∀ i < l, C₁ i = C i) : Legal e χ m Z C₁ l k p q := by
  induction u with
  | nil => exact .nil
  | slide _ v ih => exact .slide (ih d) v
  | add _ v b c ih =>
    exact .add (ih fun i h => d i (by omega)) ((d _ (by omega)).trans v) b c

end NR15.Root.Carrier
