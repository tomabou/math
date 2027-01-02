import NR15.Height.Physical
import NR53.TidyPivot
import NR53.SpinCommute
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

variable {N : Matrix I I F}

/-- On the exchanged coordinates reversing a subword is equivalent
to retaining the complementary physical input, in all characteristics. -/
theorem complementary (a : Alt K) (f : Feasible K X) (h : Principal X K N)
    (e : X.Perm (Y++Z)) : Feasible N Y ↔ Feasible K Z := by
  have n := e.nodup_iff.mp f.1
  have r := List.nodup_append.mp n
  obtain ⟨u,v⟩ := h.reorder a f.1 f.2 e
  let A := matrixForm a
  have k : physical A = K := by ext i j; exact matrix_at a i j
  obtain ⟨G,c,w,d,z⟩ := root (A:=A) n (by rwa [k])
  rw [k] at d
  have g := v.unique d
  have t := z (toggle F Y 1)
  have m : (toggle F (Y++Z)).symm (toggle F Y 1) = (toggle F Z).symm 1 := by
    apply (toggle F (Y++Z)).injective
    rw [LinearEquiv.apply_symm_apply,Spin.append,LinearEquiv.apply_symm_apply]
  rw [m,from_empty r.1] at t
  simp only [Feasible,r.1,r.2.1,true_and,g,← k]
  rw [← pf_test r.1,← criterion r.2.1,rootFlip,LinearEquiv.trans_apply,pairing_apply,t,
    mul_ne_zero_iff, and_iff_left w]
  rfl

theorem entire (a : Alt K) (f : Feasible K X) (h : Principal X K N) :
    Feasible N X := by
  refine (complementary (Y:=X) (Z:=[]) a f h (by simp)).mpr ⟨List.nodup_nil,?_⟩
  intro x _
  ext i
  exact (List.not_mem_nil i.property).elim


end NR15.Height
