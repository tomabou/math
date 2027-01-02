import NR15.Height.Potential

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

/-- Span of the even words meeting the discounted bound. This is used
only for reasoning about cancellations, never for executable tests. -/
inductive Space (θ : Option ℤ) (p : I → ℤ) (w : ℤ) : Ext F (I → F) → Prop
  | zero : Space θ p w 0
  | add {x y : D} : Space θ p w x → Space θ p w y → Space θ p w (x+y)
  | scale {x : D} (c : F) : Space θ p w x → Space θ p w (c • x)
  | term' (X : List I) : X.Nodup → Even X.length → bill θ p X ≤ w →
      Space θ p w (term F X)

theorem Space.grow (h : Space θ p w x) (b : w ≤ u) : Space θ p u x := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | term' X n e m => exact .term' X n e (m.trans b)

theorem Space.reduce (h : Space θ p w x) (η : Option ℤ) : Space η p (w+4) x := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | term' X n e m =>
    apply Space.term' X n e
    unfold bill at *
    have := saving_bound θ p X
    have := saving_bound η p X
    omega

def wipe : D →ₗ[F] D where
  toFun x := x - vac x • (1:D)
  map_add' x y := by rw [map_add,add_smul]; abel
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply,smul_sub,smul_eq_mul,smul_smul]

theorem wipe_eq (x : D) : wipe x = x - vac x • (1:D) := rfl

@[simp] theorem wipe_one : wipe (1:D) = 0 := by simp [wipe_eq]
@[simp] theorem wipe_word (i : I) (X : List I) :
    wipe (term F (i::X)) = term F (i::X) := by simp [wipe_eq,term,word]

theorem wipe_away (x : D) (r : F) :
    wipe (x + algebraMap F _ r) = wipe x := by
  rw [map_add,Algebra.algebraMap_eq_smul_one,map_smul,wipe_one,smul_zero,add_zero]


end NR15.Height
