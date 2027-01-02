import NR15.Tier.SvForce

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


theorem adj_join (q : Spin B) (w : Spin E) (p : P) :
    adj (q.chain w) p = adj w (adj q p) := by
  apply unique (B:=B.trans E)
  intro x
  rw [← pass (q.chain w),LinearEquiv.trans_apply,pass q,pass w,LinearEquiv.trans_apply]

theorem adj_pair (A : Form F V) (p : P) :
    adj (paired A) p = (p.1,A.val p.1 + p.2) := by
  apply unique (B:=pairing A)
  intro x
  rw [← pass (paired A)]
  simp only [pairing_apply,act,map_add,A.expand,A.C_cut,LinearMap.add_apply,add_assoc]

theorem adj_change (U : V ≃ₗ[F] V) (p : P) :
    adj (changed U) p = (U p.1,p.2.comp U.symm.toLinearMap) := by
  apply unique (B:=change U)
  intro x
  rw [← pass (changed U)]
  have r : (p.2.comp U.symm.toLinearMap).comp U.toLinearMap = p.2 := by ext; simp
  simp only [act,change_apply,map_add,map_mul,push_gen,cut_push,r,LinearEquiv.coe_coe]

theorem adj_lift (A : Form F V) (e : v a = 1) (p : P) :
    adj (lift_spin A _ _ e) p =
     (rebase a v p.1,(A.val p.1+p.2).comp (shear a v e).symm.toLinearMap) := by
  change adj ((paired _).chain (changed _)) p = _
  rw [adj_join (paired A) (changed (shear a v e)),adj_change,adj_pair]
  rfl

def bright (s : I → ℤ) (A : Form F V) (a : I) (v : V) (e : v a = 1) :=
  liftAt (exactForm s A) a (atPrice s a v) (by simp [atPrice,e])

theorem bright_spin (s : I → ℤ) (A : Form F V) (e : v a = 1) :
    Spin (bright s A a v e) := lift_spin _ _ _ _

theorem project_row (s : I → ℤ) (A : Form F V) (e : v a = 1)
    (m : a ∈ L)
    (w : Submodule.span F ((peak s A a v) '' S) = Submodule.span F (stars F a L)) :
    Project ((bright_spin s A e).chain (flipped a)) L S a := by
  constructor
  · have d := spreads m w
    intro i h
    refine Submodule.span_mono ?_ (d i h)
    rintro _ ⟨_,⟨_,⟨x,k,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨x,k,rfl⟩,?_⟩
    change firstVec (flip F a (bright s A a v e x)) =
      firstVec (flip F a (focus a (bright s A a v e x)))
    rw [focus_flip,first_atom]
  intro p b h
  rw [adj_join (bright_spin s A e) (flipped a)]
  have r := adj_flip_arm (i:=(b,true)) h (adj (bright_spin s A e) p)
  rw [coef_up,coef_up] at r
  rw [r]
  change -(adj (lift_spin (exactForm s A) a (atPrice s a v) (by simp [atPrice,e])) p).1 b = _
  rw [adj_lift];dsimp only;rw [rebase_other h]

end NR15.Radius
