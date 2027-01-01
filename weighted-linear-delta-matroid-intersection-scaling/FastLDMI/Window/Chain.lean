import FastLDMI.Window.Trail

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Matrix V V K} {H : (V → K) → Prop} {S U : Finset V}
  {c f g b u v : V → K} {x y : K}

namespace Link
variable (l : Link A H U g b) (t : Alt A) (n : c ⬝ᵥ b ≠ 0)
include l t n

omit [DecidableEq V] in
theorem start : Trail A H U c g := by
  have prev : Prev A H U c g := by
    intro u x p q e
    refine ⟨l.old _ p q,?_⟩
    have k := e b l.pos (l.old _ l.pos l.dark)
    rw [alternate t,l.free _ p q,neg_zero,zero_add] at k
    exact (mul_eq_zero.mp k).resolve_right n
  refine ⟨prev,?_⟩
  intro u x y p m q e
  have h (v : V → K) (r : Supp U v) (d : g ⬝ᵥ v = 0) :
      v ⬝ᵥ A *ᵥ u + x * (c ⬝ᵥ v) = 0 := by simpa [d] using e v r
  have k := h b l.pos l.dark
  rw [alternate t,l.free _ p q,neg_zero,zero_add] at k
  have xz := (mul_eq_zero.mp k).resolve_right n
  obtain ⟨a,rfl⟩ := l.rigid _ p q (fun v r d => by simpa [xz] using h v r d)
  rw [dotProduct_smul,smul_eq_mul] at m
  have az := (mul_eq_zero.mp m).resolve_right n
  obtain ⟨v,r,d⟩ := l.exposed
  have z := e _ r
  simp only [xz,az,zero_smul,mulVec_zero,dotProduct_zero,zero_mul,add_zero,zero_add] at z
  exact ⟨by rw [az,zero_smul],xz,(mul_eq_zero.mp z).resolve_right d⟩

end Link

namespace Append
variable (h : Append A H S U c f g b) (p : Trail A H S c f) (a : Alt A)
include h p a

theorem peel (w : Supp S u) (v' : Supp U v) (e : g ⬝ᵥ (u+v) = 0)
    (k : ∀ z, Supp (S ∪ U) z → H z → g ⬝ᵥ z = 0 → z ⬝ᵥ A *ᵥ (u+v) + x * (c ⬝ᵥ z) = 0) :
    g ⬝ᵥ v = 0 ∧ f ⬝ᵥ u = 0 ∧ H u ∧ x = 0 := by
  rw [dotProduct_add,h.silent _ w,zero_add] at e
  obtain ⟨d,t,r⟩ := h.enters
  have q := k b (h.pos.mono (subset_union_right ..)) (h.old _ h.pos h.dark) h.dark
  rw [h.blank,mul_zero,add_zero,mulVec_add,dotProduct_add,alternate a b u,
    alternate a b v,h.free _ v' e,neg_zero,add_zero,neg_eq_zero,r _ w] at q
  have z := (mul_eq_zero.mp q).resolve_left t
  refine ⟨e,z,p.prev _ _ w z ?_⟩
  intro t t' o
  have e' := k _ (t'.mono (subset_union_left ..)) o (h.silent _ t')
  rwa [mulVec_add,dotProduct_add,h.pair _ _ t' o v' e,add_zero] at e'

theorem prev : Prev A H (S ∪ U) c g := by
  intro t x r n v
  obtain ⟨u,w,j,m,rfl⟩ := separate r
  obtain ⟨z,_,t,e⟩ := h.peel p a j m n (fun z r t _ => v z r t)
  exact ⟨h.plus _ _ t (h.old _ m z),e⟩

end Append

end
end FastLDMI.Gliding
