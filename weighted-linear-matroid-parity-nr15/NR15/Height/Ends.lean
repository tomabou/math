import NR15.Height.Prices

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

theorem Ends.left (e : Ends κ q m (.merge α β) p)
    (h : Kept κ.Known b₀ (m+α.nodes) β π p s P B) (d : Disjoint α.zone β.zone)
    (u : m+α.nodes+β.nodes ≤ κ.count) : Ends κ q m α p := by
  intro i a
  refine (skip (Nat.le_add_right _ _) u ?_).trans ?_
  · exact fun _ l x z => Set.disjoint_left.mp d a (zone_sub h l x z)
  · simpa only [Structure.nodes,← Nat.add_assoc] using e i (Or.inl a)

theorem Ends.right (e : Ends κ q m (.merge α β) p) :
    Ends κ q (m+α.nodes) β p := by
  intro i a
  simpa only [Structure.nodes,← Nat.add_assoc] using e i (Or.inr a)

theorem Ends.raise (e : Ends κ q m (.stretchBy l α) (stretch p j l))
    (u : κ.Known (m+α.nodes) α.zone π p s l j v B) : Ends κ q m α p := by
  intro i a
  have y := e i a
  simp only [Structure.nodes,← Nat.add_assoc,stretch] at y
  simp only [local_step u.valid ((u.area i).mpr a),u.pin,Fin.val_inj,Equiv.apply_eq_iff_eq,
    show lengthAt κ (m+α.nodes) = l from u.time]
  split_ifs at y ⊢ <;> omega

theorem Ends.all (e : κ.count = α.nodes) : Ends κ p 0 α p := by
  intro i _
  simp [localAt,e]


end NR15.Height
