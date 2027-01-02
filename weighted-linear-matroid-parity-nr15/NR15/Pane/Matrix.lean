import NR15.Leaflet.Exact

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pane

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}

def cut (L : Set (Fin n)) (D : Matrix (Fin n) (Fin n) F) :=
  Matrix.of fun i j => if i ∈ L then D i j else (1 : Matrix (Fin n) (Fin n) F) i j

theorem at_row (h : i ∈ L) (D : Matrix (Fin n) (Fin n) F) (j : Fin n) :
    cut L D i j = D i j := ite_eq_left h
theorem outside (h : i ∉ L) (D : Matrix (Fin n) (Fin n) F) (j : Fin n) :
    cut L D i j = (1 : Matrix (Fin n) (Fin n) F) i j := ite_eq_right h

theorem loc (v : Internal a D) (L : Set (Fin n)) : Internal a (cut L D) := by
  intro i j h
  by_cases q : i ∈ L
  · rw [at_row q] at h; exact v i j h
  rw [outside q] at h
  exact internal_id a i j h

theorem prod (v : Internal a D) (g : Handoff.Inside L a) (G : Matrix (Fin n) (Fin n) F) :
    cut L D * cut L G = cut L (D*G) := by
  ext i j
  by_cases q : i ∈ L
  · rw [at_row q,mul_apply,mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [at_row q]
    by_cases y : D i k = 0
    · rw [y,zero_mul,zero_mul]
    rw [at_row ((g i k (v i k y)).mp q)]
  rw [outside q,mul_apply]
  simp only [outside q,Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem prod_inv (u : IsUnit D) (v : Internal a D) (g : Handoff.Inside L a) :
    cut L D * cut L D⁻¹ = 1 := by
  rw [prod v g,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)]
  ext i j
  simp [cut]

theorem invert (u : IsUnit D) (v : Internal a D) (g : Handoff.Inside L a) :
    IsUnit (cut L D) ∧ (cut L D)⁻¹ = cut L D⁻¹ := by
  have q := prod_inv u v g
  refine ⟨⟨⟨_,_,q,?_⟩,rfl⟩,Matrix.inv_eq_right_inv q⟩
  rw [prod (internal_inverse v) g,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u)]
  ext i j
  simp [cut]

end NR15.Pane
