import FastLDMI.Window.Chain

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Matrix V V K} {H : (V → K) → Prop} {S U : Finset V}
  {c f g b u v : V → K} {x y : K}

namespace Append
variable (h : Append A H S U c f g b) (p : Trail A H S c f) (a : Alt A)
include h p a

theorem trail : Trail A H (S ∪ U) c g := by
  refine ⟨h.prev p a,?_⟩
  intro t x y r n m eq
  obtain ⟨u,v,j,k,rfl⟩ := separate r
  obtain ⟨z,q,o,w⟩ := h.peel p a (x := x) j k m
    (fun e r _ g' => by simpa [g'] using eq e r)
  obtain ⟨d,dt⟩ := h.rigid v k z (by
    intro e b g'
    have l := eq e (b.mono (subset_union_right ..))
    rwa [mulVec_add,dotProduct_add,alternate a e u,h.pair _ _ j o b g',neg_zero,zero_add,
      w,zero_mul,add_zero,g',mul_zero,add_zero] at l)
  rw [dotProduct_add,dt,dotProduct_smul,h.blank,smul_zero,add_zero] at n
  obtain ⟨r,e,c'⟩ := h.enters
  have uv : u = 0 ∧ x = 0 ∧ d*r = 0 := by
    apply p.wires _ _ _ j n q
    intro l t
    have s := eq l (t.mono (subset_union_left ..))
    rw [h.silent _ t,mul_zero,add_zero,dt,mulVec_add,dotProduct_add,mulVec_smul,
      dotProduct_smul,smul_eq_mul,c' _ t,w,zero_mul,add_zero] at s
    rw [w,zero_mul,add_zero,mul_assoc]; exact s
  have dz := (mul_eq_zero.mp uv.2.2).resolve_right e
  have y0 : u+v = 0 := by rw [uv.1,dt,dz,zero_smul,add_zero]
  obtain ⟨l,m,t⟩ := h.exposed
  have last := eq l (m.mono (subset_union_right ..))
  rw [y0,mulVec_zero,dotProduct_zero,w,zero_mul,zero_add,zero_add] at last
  exact ⟨y0,w,(mul_eq_zero.mp last).resolve_right t⟩

end Append

omit [DecidableEq V] in
theorem complement (n : ∃ z, Supp S z ∧ f ⬝ᵥ z ≠ 0)
    (e : ∀ z, Supp S z → f ⬝ᵥ z = 0 → z ⬝ᵥ A *ᵥ u = 0) :
    ∃ t : K, ∀ z, Supp S z → z ⬝ᵥ A *ᵥ u + t * (f ⬝ᵥ z) = 0 := by
  obtain ⟨w,r,d⟩ := n
  refine ⟨-((w ⬝ᵥ A *ᵥ u)/(f ⬝ᵥ w)),?_⟩
  intro z p
  have b := e _ (sub_supp p r ((f ⬝ᵥ z)/(f ⬝ᵥ w))) (by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ d,sub_self])
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at b
  convert b using 1
  ring

end
end FastLDMI.Gliding
