import NR15.Root.Response
import NR15.Root.Split

/-! A shortest directed cycle of response components gives a
regular principal block. This is a matrix-kernel proof, with no
choice of Pfaffian sign and no restriction on the characteristic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew Matrix Finset
variable {F H : Type} [Field F] [Fintype H] {V : H → Type} [∀ i, Fintype (V i)]
  {B : ∀ i j, Matrix (V i) (V j) F} {c w x : ∀ i, V i → F}
  {σ : Equiv.Perm H}

def fields (B : ∀ i j, Matrix (V i) (V j) F) : Matrix (Σ i, V i) (Σ i, V i) F :=
  Matrix.of fun a b => B a.1 b.1 a.2 b.2

def Balanced (B : ∀ i j, Matrix (V i) (V j) F) (x : ∀ i,V i → F) :=
  ∀ i, ∑ j, B i j *ᵥ x j = 0

theorem test_zero (h : Balanced B x) (i) (v : V i → F) :
    ∑ j, v ⬝ᵥ B i j *ᵥ x j = 0 := by
  rw [← dotProduct_sum,h i,dotProduct_zero]

theorem regular (h : ∀ x, Balanced B x → ∀ i, x i = 0) : Regular (fields B) := by
  intro y hy
  have e : Balanced B (fun i => y ∘ Sigma.mk i) := by
    intro i
    ext j
    have q := congrFun hy ⟨i,j⟩
    rw [mulVec,dotProduct,Fintype.sum_sigma] at q
    rw [Finset.sum_apply]
    exact q
  exact funext fun i => congrFun (h _ e i.1) i.2

structure Loop (B : ∀ i j, Matrix (V i) (V j) F) (c w : ∀ i,V i → F)
    (σ : Equiv.Perm H) : Prop where
  alt : Alt (fields B)
  turn : ∀ i, i ≠ σ i
  line : ∀ i, Line (B i i) (c i) (w i)
  ortho : ∀ i j, i ≠ j → ∀ y z, c i ⬝ᵥ y = 0 → c j ⬝ᵥ z = 0 → y ⬝ᵥ B i j *ᵥ z = 0
  silent : ∀ i j, i ≠ j → σ i ≠ j → ∀ z, w i ⬝ᵥ B i j *ᵥ z = 0
  active : ∀ i, ∃ z, w i ⬝ᵥ B i (σ i) *ᵥ z ≠ 0

namespace Loop
variable (a : Loop B c w σ)
include a

theorem side (i) : Alt (B i i) := by classical exact Binary.restricted a.alt (Sigma.mk i)

theorem flip (i j) (v : V i → F) (y : V j → F) :
    v ⬝ᵥ B i j *ᵥ y = -(y ⬝ᵥ B j i *ᵥ v) := by
  classical
  have e : (B i j)ᵀ = -B j i := by
    ext u z
    exact a.alt.entry ⟨i,z⟩ ⟨j,u⟩
  rw [dotProduct_mulVec,← mulVec_transpose,e,neg_mulVec,neg_dotProduct,dotProduct_comm]

theorem constrained (h : Balanced B x) (i) : c i ⬝ᵥ x i = 0 := by
  classical
  obtain ⟨i,rfl⟩ := σ.surjective i
  have t := test_zero h i (w i)
  rw [sum_eq_single (σ i)] at t
  · let z := (B i (σ i))ᵀ *ᵥ w i
    have e (v) : z ⬝ᵥ v = w i ⬝ᵥ B i (σ i) *ᵥ v := by
      rw [dotProduct_mulVec,← mulVec_transpose]
    obtain ⟨b,u⟩ := annihilator (c:=c (σ i)) (z:=z) (by
      intro y p
      rw [e]
      exact a.ortho _ _ (a.turn i) _ _ (a.line i).zero.1 p)
    obtain ⟨y,g⟩ := a.active i
    rw [← e,u,smul_dotProduct,smul_eq_mul] at t g
    exact (mul_eq_zero.mp t).resolve_left (mul_ne_zero_iff.mp g).1
  · intro j _ n
    by_cases d : i = j
    · subst j
      exact (a.side i).annihilate (a.line i).zero.2 _
    exact a.silent _ _ d (Ne.symm n) _
  simp

theorem proportional (h : Balanced B x) (i) : ∃ d : F, x i = d • w i := by
  classical
  have e : ∀ y, c i ⬝ᵥ y = 0 → (B i i *ᵥ x i) ⬝ᵥ y = 0 := by
    intro y m
    rw [dotProduct_comm]
    have t := test_zero h i y
    rw [sum_eq_single i] at t
    · exact t
    · intro j _ ne
      exact a.ortho _ _ (Ne.symm ne) _ _ m (a.constrained h j)
    simp
  obtain ⟨b,u⟩ := annihilator e
  exact ((a.line i).unique (a.constrained h i) u).2

theorem regularity : Regular (fields B) := by
  classical
  apply regular
  intro x h i
  obtain ⟨z,e⟩ := a.active i
  have t := test_zero h (σ i) z
  rw [sum_eq_single i] at t
  · obtain ⟨d,u⟩ := a.proportional h i
    rw [a.flip,u,smul_dotProduct,smul_eq_mul,neg_eq_zero] at t
    rw [u,(mul_eq_zero.mp t).resolve_right e,zero_smul]
  · intro j _ n
    obtain ⟨d,u⟩ := a.proportional h j
    rw [a.flip,u,smul_dotProduct]
    by_cases q : j = σ i
    · subst j
      rw [(a.side _).annihilate (a.line _).zero.2,smul_zero,neg_zero]
    rw [a.silent _ _ q (fun v => n (σ.injective v)),smul_zero,neg_zero]
  simp

end Loop
end NR15.Root.Path
