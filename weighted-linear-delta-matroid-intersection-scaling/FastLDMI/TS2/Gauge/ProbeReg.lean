import FastLDMI.TS2.Gauge.Probe

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Port

variable {S : Finset V}

theorem Probe.reg (p : Probe B S f) (v : b₀ ∉ S) (z : f b₀ = 0)
    (left : ∀ i, B b₀ i = 0) (right : ∀ i, B i b₀ = 0) :
    Reg (B + spoke b₀ f) (S ∪ {b₀}) := by
  intro y e
  let x := y - y b₀ • unitVec K b₀
  have w : Supp S x := by
    intro i m
    by_cases h : i = b₀
    · subst i; simp [x]
    simp [x,h,e.1 i (by simp [h,m])]
  have j : f ⬝ᵥ y = 0 := by
    have h := e.2 b₀ (by simp)
    simpa [mv,add_apply,left,atHead _ _ _ z,dotProduct] using h
  have k : f ⬝ᵥ x = 0 := by
    rw [show x = _ from rfl,dotProduct_sub,dotProduct_smul,Star.dot_unit,z,j]
    simp
  have u : ∀ i ∈ S, (B *ᵥ x) i = y b₀ * f i := by
    intro i a
    have n : i ≠ b₀ := fun b => v (b ▸ a)
    have h : ((B + spoke b₀ f) *ᵥ y) i = 0 := e.2 i (mem_union_left _ a)
    rw [add_mulVec,spoke,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,j,
      Star.unit_dot] at h
    change (B *ᵥ y) i + (unitVec K b₀ i * 0 - f i * y b₀) = 0 at h
    have x₀ : (B *ᵥ x) i = (B *ᵥ y) i := by
      simp [x,mulVec,dotProduct_sub,dotProduct_smul,Star.dot_unit,right]
    rw [x₀]
    simpa [n,mul_comm,sub_eq_zero,←sub_eq_add_neg] using h
  obtain ⟨d,r⟩ := p x (y b₀) w k u
  have : y = 0 := by simpa [x,r] using d
  exact fun i => congrFun this i

structure Reserve (m : V → V) (B : Matrix V V K) (h b : V) (f : V → K) : Prop where
  different : h ≠ b
  off : f b = 0
  isolated : Isolated id {b} m
  left : ∀ i, B b i = 0
  right : ∀ i, B i b = 0

theorem Reserve.pass {m : V → V} (p : Reserve m B h b₀ f)
    (k : Star.Pass (Motion.head m {h}) (Motion.extend B) (Motion.source _ _) (extra f)) :
    Mark m B h b₀ f := by
  obtain ⟨r,w,e⟩ := ofPass k
  have v := p.isolated.disjoint w
  rw [image_id,disjoint_singleton_right] at v
  have a : b₀ ∉ spread m r ∪ {h} := by simp [v,p.different.symm]
  refine ⟨r,w,?_⟩
  rw [show spread m r ∪ {h,b₀} = spread m r ∪ {h} ∪ {b₀} by ext;simp]
  exact e.reg a p.off p.left p.right

end Gauge

end
end FastLDMI.TS2
