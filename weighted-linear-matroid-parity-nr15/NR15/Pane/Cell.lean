import NR15.Pane.Pull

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

def core (L : Set (Fin n)) (K : Matrix (Fin n) (Fin n) F) :=
  Matrix.of (fun i j => if i ∈ L ∧ j ∈ L then K i j else 0)

theorem core_alt (u : Alt K) (L : Set (Fin n)) : Alt (core L K) := by
  apply Wedge.alt_of_entries
  · intro i; simp [core,u.diagonal]
  intro i j
  by_cases m : i ∈ L ∧ j ∈ L
  · simp [core,m.1,m.2,u.entry i j]
  simp [core,m,mt And.symm m]

theorem core_move (u : Internal a G) (g : Handoff.Inside L a) (J : Matrix (Fin n) (Fin n) F) :
    core L (transport G J) = transport (cut L G) (core L J) := by
  ext i j
  by_cases h : i ∈ L ∧ j ∈ L
  · rw [core,of_apply,ite_eq_left h]
    simp only [transport,mul_apply,transpose_apply,at_row h.1,at_row h.2]
    apply sum_congr rfl
    intro y _
    by_cases l : G j y = 0
    · rw [l,mul_zero,mul_zero]
    refine congrArg (· * G j y) (sum_congr rfl ?_)
    intro x _
    by_cases e : G i x = 0
    · rw [e,zero_mul,zero_mul]
    rw [core,of_apply,ite_eq_left ⟨(g _ _ (u _ _ e)).mp h.1,(g _ _ (u _ _ l)).mp h.2⟩]
  rw [core,of_apply,ite_eq_right h]
  symm
  by_contra b
  obtain ⟨x,y,t,v,w⟩ := transport_trace b
  apply w
  rw [core,of_apply,ite_eq_right]
  exact fun k => h ⟨(g _ _ (loc u L _ _ t)).mpr k.1,(g _ _ (loc u L _ _ v)).mpr k.2⟩

theorem legal (g : ∀ i ∈ L, ∀ j ∈ L, b i = b j) (k : SoundAt b p a K)
    (t : Graded K χ Bool.not) (u : Alt (core L (Middle.outside a K))) :
    Wedge.Legal (clamp L p) (Branched.signs χ) (matrixForm u) := by
  intro i j f
  rw [matrix_at,core,of_apply,Middle.outside,of_apply] at f
  split at f
  next e =>
    split at f
    · contradiction
    next d =>
      have s₀ := graded_off t i j f
      rw [clamp,clamp,ite_eq_left e.1,ite_eq_left e.2]
      refine ⟨k i j (g i e.1 j e.2) d f,?_⟩
      cases t₁ : χ i <;> cases t₂ : χ j <;> simp [Branched.signs,t₁,t₂] at *
  contradiction

end NR15.Pane
