import NR53.TieLabSparseCorrect

/-! The valuation of a cut is measured on the whole space of
creation and deletion operators. The covector obtained by testing a
single spinor against an arbitrary linear functional is convenient
for checking invariance under an operator, including in characteristic
two. -/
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


def cPair (p q : P) := p.2 q.1 + q.2 p.1

theorem cPair_add (p q r : P) : cPair p (q+r) = cPair p q + cPair p r := by
  simp only [cPair,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply];ring

theorem cPair_smul (p q : P) (a : F) : cPair p (a • q) = a*cPair p q := by
  simp [cPair,mul_add]

theorem cPair_adj (h : Spin B) (p q : P) : cPair (adj h p) (adj h q) = cPair p q := by
  have t := polar p q (B.symm 1)
  have v := congrArg B t
  rw [map_add,pass h,pass h,pass h,pass h,map_smul,polar,B.apply_symm_apply] at v
  simpa [cPair] using congrArg vac v

def Guard (M : Endo) (x : D) :=
  ∀ (p : P) (f : D →ₗ[F] F),
    (∀ q : P, cPair p q = f (act q x)) → act (M p) x = 0

theorem Guard.transport (h : Guard M x) (g : Spin B)
    (e : ∀ p, N (adj g p) = adj g (M p)) : Guard N (B x) := by
  intro p f w
  obtain ⟨p,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj g) p
  rw [e,← pass g,h p (f.comp B.toLinearMap),map_zero]
  intro q
  rw [← cPair_adj g,w,← pass g]
  rfl

theorem cPair_first (x : D) (q : P) : cPair (firstVec x,0) q = vac (act q x) := by
  simp [cPair,act,eval_first]

theorem Guard.first (h : Guard M x) : act (M (firstVec x,0)) x = 0 :=
  h _ vac.toLinearMap (cPair_first x)

end NR15.Radius
