import NR15.Tier.SvDistance
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

variable {W G : Matrix I I F} {C : Form F (I → F)} {R : (I → F) ≃ₗ[F] (I → F)}


theorem Interior.nested (u : Interior g L) (e : L ⊆ J ∨ Disjoint L J) : Slice g J := by
  intro i j h
  by_cases y : j.1 ∈ L
  · have k := (u.slice _ _ h).mpr y
    rcases e with m|m
    · exact iff_of_true (m k) (m y)
    exact iff_of_false (Set.disjoint_left.mp m k) (Set.disjoint_left.mp m y)
  rw [slot,u _ y,coef_letter] at h
  by_cases m : j = i
  · rw [m]
  exact False.elim (h (ite_eq_right m))

theorem Slice.comp (k : Slice g L) (m : Slice g' L) : Slice (g.chain g') L := by
  intro i j z
  rw [show adj (g.chain g') = (adj g').comp (adj g) by
    exact LinearMap.ext (fun p => adj_join g g' p),slot_comp] at z
  obtain ⟨u,_,e⟩ := exists_ne_zero_of_sum_ne_zero z
  exact (m _ _ (right_ne_zero_of_mul e)).trans (k _ _ (left_ne_zero_of_mul e))

theorem closed_slice (b : Built r₀ α π s t P₀ B) (u : Closed L α) (g : Spin B) :
    Slice g L := by
  induction b with
  | void | pair => exact (inside_plain _).slice
  | merge a b d l r =>
    obtain ⟨g,_,_,_,_⟩ := build a (Closed.paired (Y:=L) (fun i j h => u _ _ (Or.inl h)))
    obtain ⟨g',_,_,_,_⟩ := build b (Closed.paired (Y:=L) (fun i j h => u _ _ (Or.inr h)))
    exact (l (fun i j h => u _ _ (Or.inl h)) g).comp (r (fun i j h => u _ _ (Or.inr h)) g')
  | @raise α π s t P₀ A₀ l a v h A child pos held allow legal off small range all c =>
    have y : Closed L α := fun i j k => u _ _ (Spin.Structure.member k)
    obtain ⟨g,_,_,_,_⟩ := build child y.paired
    exact (c y g).comp ((Interior.lift h held off small).nested (not_not.mp u.no))
  | adjust _ _ _ c => exact c u _

end NR15.Radius

