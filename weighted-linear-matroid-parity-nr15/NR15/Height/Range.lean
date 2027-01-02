import NR15.Height.Ends

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}
open Finset
variable {t k₁ k₂ : ℕ}
variable {S : Finset ℕ} {off : ℕ → ℤ}
variable {J : Type} {C : Finset J} {pieces : J → Finset ℕ} {times : J → ℕ → ℤ}

structure InRange (κ : Archive F I) (q : I → ℤ) (t : ℕ) : Prop where
  pin : ∃ i, (κ.flags t).1 = (κ.axes i).val ∧ κ.zone t i ∧ κ.col t i = 1
  active : ∀ i, κ.col t i ≠ 0 → κ.zone t i ∧ beginAt κ t ≤ localAt κ q t i ∧
    localAt κ q t i < beginAt κ t + 2*lengthAt κ t

theorem in_range (e : Kept κ.Known b₀ m α π p s P B)
    (c : b₀ = true) (d : Ends κ q m α p) (g : m+α.nodes ≤ κ.count)
    (a : m ≤ t) (b : t < m+α.nodes) :
    InRange κ q t := by
  induction e with
  | void | pair => simp [Structure.nodes] at b; omega
  | @merge m α β _ _ _ _ _ _ _ _ f y h u =>
    simp only [Structure.nodes,← Nat.add_assoc] at b g
    rcases lt_or_ge t (m+α.nodes) with l|l
    · exact h (d.left f y g) (by omega) a l
    · exact u d.right g l b
  | @raise m α π p s _ _ l j v r _ _ _ z y _ _ _ f w _ k h =>
    simp only [Structure.nodes] at b
    have d₁ := d.raise k
    by_cases u : t = m+α.nodes
    · subst t
      refine ⟨⟨j,k.pin,(k.area j).mpr z,k.row.symm ▸ r⟩,?_⟩
      intro i l'
      rw [k.row] at l'
      have z₁ : i ∈ α.zone := by by_contra t; exact l' (f _ t)
      rw [d₁ i z₁,show lengthAt κ (m+α.nodes) = l from k.time,
        show beginAt κ (m+α.nodes) = p j from k.base]
      exact ⟨(k.area i).mpr z₁,(y i l').1,by have := w c i l'; omega⟩
    · exact h d₁ (Nat.le_of_lt k.valid) a (by omega)
  | adjust _ _ z h =>
    exact h (fun i l => (d _ l).trans (z _ l).2.1.symm) g a b


end NR15.Height
