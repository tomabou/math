import NR15.Tier.SvChange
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

theorem similar (g : Spin B) (g' : Spin E) (e : B = E) (u : Bound s t (adj g') d) :
    Bound s t (adj g) d := by
  subst E;exact u

theorem Window.relative (h : Window s t W d) (b : B 1 = 1) (v : E 1 = 1)
    (q : form B = form E) (r : ∀ x, Wᵀ *ᵥ mat E x = mat B x) :
    Bound s t (adj (g.reverse.chain g')) d := by
  apply similar _ _ (switch_change g g' b v q)
  apply h.move
  intro x
  change Wᵀ *ᵥ mat E ((middle g (vac_ne b)).symm x) = x
  rw [r]
  exact (middle g (vac_ne b)).apply_symm_apply x

theorem Window.compare (h : Window s t W d) (b : B 1 = 1) (v : E 1 = 1)
    (q : forestForm A B = forestForm C E) (r : ∀ x, Wᵀ *ᵥ mat E x = mat B x)
    (m : Bound t t (shift (g'.chain (paired C)) N) 0) :
    Bound s s (shift (g.chain (paired A)) N) (2*d) := by
  let p := g.chain (paired A)
  let p' := g'.chain (paired C)
  have o := h.relative (g:=p) (g':=p') (root_one b A) (root_one v C) q
    (fun x => by rw [root_mat g' v,root_mat g b];exact r x)
  have e : shift (p.reverse.chain p') (shift p N) = shift p' N := by
    rw [shift_chain p.reverse p',unshift]
  rw [← e] at m
  simpa only [zero_add] using m.unconj o

def Closed (Y : Set I) (α : Spin.Structure I) :=
  ∀ i j, α.together i j → i ∈ Y → j ∈ Y

theorem Closed.no (m : Closed Y (.stretchBy l α)) :
    ¬Divides Y α.zone := by
  intro n
  obtain ⟨i,g,u⟩ := Set.not_disjoint_iff.mp (fun e => n (Or.inr e))
  exact n (Or.inl (fun j h => m i j ⟨g,h⟩ u))

theorem Closed.zero (m : Closed Y α) : radius Y α = 0 := by
  induction α with
  | void | pair => rfl
  | merge α β u v =>
    rw [radius,u (fun i j h => m i j (Or.inl h)),v (fun i j h => m i j (Or.inr h)),max_self]
  | stretchBy => rw [radius,ite_eq_right m.no]

theorem Closed.paired (m : Closed Y α) : Paired Y α := by
  induction α with
  | void => trivial
  | pair i j => exact ⟨m i j (by simp [Structure.together]),m j i (by simp [Structure.together])⟩
  | merge α β u v =>
    exact ⟨u (fun i j h => m i j (Or.inl h)),v (fun i j h => m i j (Or.inr h))⟩
  | stretchBy _ _ u =>
    exact u (fun i j h => m i j (Spin.Structure.member h))

end NR15.Radius
