import NR53.TwoPart

/-! P.14. The hyperbolic space of creation and deletion operators. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

section

namespace Spin

def act (p : P) (a : D) : D := gen F p.1 * a + cut p.2 a

theorem act_add (p q : P) (a : D) : act (p+q) a = act p a + act q a := by
  simp [act,add_mul]
  abel

theorem act_smul (c : F) (p : P) (a : D) : act (c • p) a = c • act p a := by
  simp [act,smul_add]

theorem act_unique {p q : P} (h : ∀ a, act p a = act q a) : p = q := by
  have r : p.1 = q.1 := by simpa [act] using congrArg firstVec (h 1)
  refine Prod.ext r ?_
  ext x
  simpa [act,CliffordAlgebra.contractLeft_ι] using congrArg vac (h (gen F x))

theorem square (p : P) (a : D) : act p (act p a) = p.2 p.1 • a := by
  rw [act,act,mul_add,← mul_assoc,gen_self,zero_mul,zero_add,
      map_add,cut_gen,CliffordAlgebra.contractLeft_contractLeft,add_zero]
  abel

theorem polar (p q : P) (a : D) :
    act p (act q a) + act q (act p a) = (p.2 q.1 + q.2 p.1) • a := by
  have h := square (p+q) a
  have k (v : P) (x y : D) : act v (x+y) = act v x + act v y := by
    simp only [act,mul_add,map_add]; abel
  rw [act_add,act_add,k,k,square,square] at h
  simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,add_smul] at h
  rw [add_smul]
  exact add_left_cancel (a:=p.2 p.1 • a) (add_right_cancel (b:=q.2 q.1 • a)
    (by convert h using 1 <;> abel))

end Spin

def Spin (B : Op) := ∀ p : P, ∃ q : P, ∀ a, B (Spin.act p a) = Spin.act q (B a)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

theorem chain (h : Spin B) (g : Spin E) : Spin (B.trans E) := by
  intro p
  obtain ⟨q,hq⟩ := h p
  obtain ⟨r,hr⟩ := g q
  exact ⟨r,fun a => by rw [LinearEquiv.trans_apply,hq,hr,LinearEquiv.trans_apply]⟩

theorem unique {p q : P} (h : ∀ a, act p (B a) = act q (B a)) : p = q := by
  apply act_unique
  intro a
  obtain ⟨b,rfl⟩ := B.surjective a
  exact h b

def adj (h : Spin B) : P →ₗ[F] P where
  toFun p := (h p).choose
  map_add' := by
    intro p q
    apply unique (B:=B)
    intro a
    rw [← (h _).choose_spec,act_add,map_add,(h p).choose_spec,(h q).choose_spec,act_add]
  map_smul' := by
    intro c p
    apply unique (B:=B)
    intro a
    rw [← (h _).choose_spec,act_smul,map_smul,(h p).choose_spec,RingHom.id_apply,act_smul]

theorem pass (h : Spin B) (p : P) (a : D) : B (act p a) = act (adj h p) (B a) :=
  (h p).choose_spec a

theorem adj_inj (h : Spin B) : Function.Injective (adj h) := by
  intro p q e
  apply act_unique
  intro a
  apply B.injective
  rw [pass h,e,pass h]

theorem reverse [Fintype I] (h : Spin B) : Spin B.symm := by
  intro q
  obtain ⟨p,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj h) q
  exact ⟨p,fun a => by apply B.injective; rw [pass h]; simp only [B.apply_symm_apply]⟩

end Spin

end

/-! Contraction, change of coordinates and axis reversal preserve the space of linear operators. -/
namespace Spin

def pairing (A : Form F (I → F)) : Op :=
  CliffordAlgebra.changeFormEquiv A.neg_zero

@[simp] theorem pairing_apply (A : Form F (I → F)) (a : D) :
    pairing A a = A.C a := rfl

theorem paired (A : Form F (I → F)) : Spin (pairing A) := by
  intro p
  refine ⟨(p.1,A.val p.1+p.2),fun a => ?_⟩
  simp only [pairing_apply,act,map_add,A.expand,A.C_cut,LinearMap.add_apply,add_assoc]

theorem push_back (M : (I → F) ≃ₗ[F] (I → F)) (a : D) :
    push M.symm.toLinearMap (push M.toLinearMap a) = a := by
  induction a using Wedge.induction with
  | scalar r => rw [AlgHom.commutes,AlgHom.commutes]
  | add x y g h => rw [map_add,map_add,g,h]
  | left x y g => simp only [map_mul,push_gen,g,LinearEquiv.coe_coe,M.symm_apply_apply]

def change (M : (I → F) ≃ₗ[F] (I → F)) : Op where
  toFun := push M.toLinearMap
  invFun := push M.symm.toLinearMap
  left_inv := push_back M
  right_inv := push_back M.symm
  map_add' := map_add _
  map_smul' := map_smul _

@[simp] theorem change_apply (M : (I → F) ≃ₗ[F] (I → F)) (a : D) :
    change M a = push M.toLinearMap a := rfl

theorem changed (M : (I → F) ≃ₗ[F] (I → F)) : Spin (change M) := by
  intro p
  refine ⟨(M p.1,p.2.comp M.symm.toLinearMap),fun a => ?_⟩
  have r : (p.2.comp M.symm.toLinearMap).comp M.toLinearMap = p.2 := by ext; simp
  simp only [act,change_apply,map_add,map_mul,push_gen,cut_push,r,LinearEquiv.coe_coe]

def reflect (p : P) (h : p.2 p.1 = 1) : Op :=
  LinearEquiv.ofInvolutive
    (show D →ₗ[F] D from
     { toFun := act p
       map_add' := fun x y => by simp only [act,mul_add,map_add]; abel
       map_smul' := fun c a => by simp [act,smul_add] })
    (fun a => (square p a).trans (by rw [h,one_smul]))

theorem reflect_apply (p : P) (h : p.2 p.1 = 1) (a : D) :
    reflect p h a = act p a := rfl

theorem reflected (p : P) (h : p.2 p.1 = 1) : Spin (reflect p h) := by
  intro q
  refine ⟨(p.2 q.1 + q.2 p.1) • p + (-1:F) • q,fun a => ?_⟩
  rw [reflect_apply,reflect_apply,act_add,act_smul,act_smul,square,h,one_smul,
      neg_one_smul,← polar]
  abel

variable [DecidableEq I]
variable (F) in
def flip (i : I) : Op :=
  reflect (axis F i,coord F i) (by simp [coord,axis])

theorem flipped (i : I) : Spin (flip F i) := reflected _ _

@[simp] theorem flip_apply (i : I) (a : D) :
    flip F i a = basisElt F i * a + cut (coord F i) a := rfl

theorem flip_twice (i : I) (a : D) : flip F i (flip F i a) = a :=
  (flip F i).symm_apply_apply a

end Spin

end NR53.Wedge
