import NR15.Tier.SzLower
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}

def twist (M K : Matrix I I F) := Matrix.of fun i j => M i ⬝ᵥ K *ᵥ M j

theorem twist_eq (M K : Matrix I I F) : twist M K = M * K * Mᵀ := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  congr 1

theorem twist_dot (u : M i = axis F i - a • axis F h) :
    twist M K i = M *ᵥ (K i - a • K h) := by
  ext j
  change M i ⬝ᵥ K *ᵥ M j = M j ⬝ᵥ _
  rw [u,sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,dotProduct_comm (M j),
    sub_dotProduct,smul_dotProduct]
  rfl

theorem twist_axis (u : M i = axis F i) : twist M K i = M *ᵥ K i := by
  simpa using (twist_dot (K:=K) (a:=0) (h:=i) (by rw [u,zero_smul,sub_zero] : M i = _))

theorem move_axis (u : M i = axis F i) : (M *ᵥ c) i = c i := by
  change M i ⬝ᵥ c = _
  rw [u,axis_dot]

theorem move_action (u : M i = axis F i - a • axis F h) :
    (M *ᵥ c) i = c i - a*c h := by
  change M i ⬝ᵥ c = _
  rw [u,sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,smul_eq_mul]

def Keeps (σ : Option (I × I)) (M : Matrix I I F) : Prop :=
  match σ with
  | none => True
  | some (i,j) => ∀ y z, slope (M *ᵥ y) (M *ᵥ z) i j = slope y z i j

theorem keep_step (u : M i = axis F i) (w : M j = axis F j - a • axis F i) :
    Keeps (some (i,j)) M := by
  intro y z
  rw [slope,slope,move_axis u,move_axis u,move_action w,move_action w]
  ring

theorem Keeps.slide (v : Keeps σ M) (u : M i = axis F i - a • axis F h) :
    measure σ (twist M K) (M *ᵥ c) i =
      measure σ K c i - a * measure σ K c h := by
  cases σ with
  | none => exact move_action u
  | some l =>
    obtain ⟨k,j⟩ := l
    rw [measure,measure,measure,twist_dot u]
    change ∀ y z, slope (M *ᵥ y) (M *ᵥ z) k j = slope y z k j at v
    rw [v]
    simp only [slope,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem Keeps.fixed (v : Keeps σ M) (u : M i = axis F i) :
    measure σ (twist M K) (M *ᵥ c) i = measure σ K c i := by
  simpa using (v.slide (K:=K) (c:=c) (a:=0) (h:=i)
    (by rw [u,zero_smul,sub_zero] : M i = _))

end NR15.Petal
