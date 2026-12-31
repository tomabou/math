import NR53.RouteKnown

/-! Every slot of a known postorder segment has a valid pin and mask. The mask family is laminar in child-first order. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}
variable {κ : Archive F I} {b₀ b₁ u₀ : ℕ}

structure Archive.Span (κ : Archive F I) (o o' : ℕ) (L : Set I) : Prop where
  inside : ∀ b, o ≤ b → b < o' → ∀ i, κ.zone b i → i ∈ L
  active : ∀ b, o ≤ b → b < o' → ∃ i, (κ.flags b).1 = (κ.axes i).val ∧ κ.zone b i
  nested : ∀ b c, o ≤ b → b ≤ c → c < o' →
    (∀ i, κ.zone b i → κ.zone c i) ∨ (∀ i, κ.zone b i → ¬ κ.zone c i)

omit [Fintype I] [DecidableEq I] in
theorem Archive.Span.empty : κ.Span o o L := by
  constructor <;> intros <;> omega

omit [Fintype I] [DecidableEq I] in
theorem Archive.Span.join (a : κ.Span o b₀ L) (b : κ.Span b₀ o' J)
    (d : Disjoint L J) : κ.Span o o' (L ∪ J) := by
  constructor
  · intro i h t j v
    by_cases p : i < b₀
    · exact .inl (a.inside i h p j v)
    · exact .inr (b.inside i (by omega) t j v)
  · intro i h t
    by_cases p : i < b₀
    · exact a.active i h p
    · exact b.active i (by omega) t
  · intro i j e t h
    by_cases p : j < b₀
    · exact a.nested i j e t p
    by_cases q : i < b₀
    · exact .inr fun k v l =>
        Set.disjoint_left.mp d (a.inside i e q k v) (b.inside j (by omega) h k l)
    · exact b.nested i j (by omega) t h

omit [Fintype I] [DecidableEq I] in
theorem Archive.Span.next (a : κ.Span o o' L)
    (h : j ∈ L) (e : κ.Known o' L π p s l j v A₀) : κ.Span o (o'+1) L := by
  constructor
  · intro i b c k v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ c) with r|r
    · subst i;exact (e.area k).mp v
    · exact a.inside i b r k v
  · intro i b c
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ c) with r|r
    · subst i;exact ⟨j,e.pin,(e.area j).mpr h⟩
    · exact a.active i b r
  · intro i j u x y
    by_cases m : j < o'
    · exact a.nested i j u x m
    have : j = o' := by omega
    subst j
    rcases Nat.eq_or_lt_of_le x with r|r
    · subst i;exact .inl fun _ h => h
    · exact .inl fun k t => (e.area k).mpr (a.inside i u r k t)

theorem Taped.span (g : Taped κ.Known r o α π p s P₀ A₀) : κ.Span o (o+α.nodes) α.zone := by
  induction g with
  | void | pair => exact .empty
  | merge _ _ d a b =>
    rw [Structure.nodes,← Nat.add_assoc]
    exact a.join b d
  | raise _ _ h _ _ _ _ _ _ e a =>
    rw [Structure.nodes,← Nat.add_assoc]
    exact a.next h e
  | adjust _ _ _ a => exact a

end Spin

end NR53.Wedge
