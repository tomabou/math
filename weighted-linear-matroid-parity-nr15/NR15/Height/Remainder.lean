import NR15.Height.Physical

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

theorem pick_remainder (e : Built b₀ α π p s P B) (a : Pick α X)
    (b : Pick α Y) (h : ∀ i ∈ Y, i ∈ X) :
    ∃ R, Pick α R ∧ X.Perm (Y++R) := by
  induction e generalizing X Y with
  | void =>
    cases a; cases b; exact ⟨[],.void,.refl _⟩
  | @pair i j _ _ _ _ _ _ =>
    cases b with
    | empty => exact ⟨X,a,.refl _⟩
    | full =>
      cases a with
      | empty => exact (List.not_mem_nil (h _ (List.mem_cons_self ..))).elim
      | full => exact ⟨[],.empty,by simp⟩
  | @merge α β _ _ _ _ _ _ _ _ _ d l r =>
    cases a with
    | @both _ _ A₁ A₂ u v =>
      cases b with
      | @both _ _ B₁ B₂ w t =>
        obtain ⟨R,m,f⟩ := l u w fun i c =>
          (List.mem_append.mp (h i (List.mem_append.mpr (.inl c)))).resolve_right
            fun z => Set.disjoint_left.mp d (w.belongs i c) (v.belongs i z)
        obtain ⟨S,g,y⟩ := r v t fun i c =>
          (List.mem_append.mp (h i (List.mem_append.mpr (.inr c)))).resolve_left
            fun z => Set.disjoint_left.mp d (u.belongs i z) (t.belongs i c)
        refine ⟨_,.both m g,(f.append y).trans ?_⟩
        have t' := ((show (R++B₂).Perm (B₂++R) from List.perm_append_comm).append_right S).append_left B₁
        simpa only [List.append_assoc] using t'
  | raise _ _ _ _ _ _ _ _ _ ih =>
    cases a with
    | high a =>
      cases b with
      | high b =>
        obtain ⟨R,t,g⟩ := ih a b h
        exact ⟨_,.high t,g⟩
  | adjust _ _ _ ih => exact ih a b h


end NR15.Height
