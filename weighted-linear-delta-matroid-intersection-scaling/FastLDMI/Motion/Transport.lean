import FastLDMI.Motion.Slack
import FastLDMI.Rebuild.Hub

/-!
# Moving a two-axis test between index sets

We may also replace the probing row by any row in the same projective
class modulo the source row. This permits a choice of hub different
from the one used during a scan.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
open Port Star
variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
  {m : V → V} {B : Matrix V V K} {i j : V} {f r : V → K}
  {n : U → U} {A : Matrix U U K} {g w : U → K} {J : Finset V}

omit [DecidableEq V] in
theorem pass_map (e : V → U) (h : Function.Injective e)
    (t : ∀ i, n (e i) = e (m i)) (b : ∀ i j, B i j = A (e i) (e j))
    (c : ∀ i, f i = g (e i)) (d : ∀ i, r i = w (e i))
    (p : Pass m B f r) : Pass n A g w := by
  obtain ⟨D,y⟩ := p
  let a := Sum.map (id : Bool → Bool) (Sum.map e e)
  have k : Function.Injective a := Function.Injective.sumMap (Function.injective_id)
    (Function.Injective.sumMap h h)
  have image : (axes (univ : Finset Bool) D).image a = axes univ (D.image e) := by
    ext v; rcases v with v|(v|v) <;> simp [a,Sum.exists,mem_image]
  refine ⟨D.image e,?_⟩
  unfold Complete
  rw [← image]
  refine (reg_image (A := duplicate m B f r) k ?_).mpr y
  have ptr (v : V ⊕ V) : pointer n (Sum.map e e v) = e (pointer m v) := by
    cases v
    · exact t _
    rfl
  have src (x : Bool) (i : V) : target f r x i = target g w x (e i) := by
    cases x; exact c _; exact d _
  rintro (x|x) _ (z|z) _ <;> simp only [duplicate,a,Sum.map_inl,Sum.map_inr,id_eq,ptr,b,src]

theorem Power.transport (p : Power m B i f) (e : V ≃ U)
    (t : ∀ x, n (e x) = e (m x)) (b : ∀ x y, B x y = A (e x) (e y))
    (c : ∀ x, f x = g (e x)) : Power n A (e i) g := by
  intro w nw z
  have u : w ∘ e ≠ 0 := by
    intro a
    exact nw (funext fun x => by
      obtain ⟨x,rfl⟩ := e.surjective x; exact congrFun a x)
  exact pass_map _ e.injective t b c (fun _ => rfl) (p _ u z)

omit [DecidableEq V] in
theorem KernelTest.rebase (p : KernelTest B J f (r - r i • f))
    {v : K} (n : v ≠ 0) : KernelTest B J (v • f) r := by
  intro z a b k x y eq
  rw [smul_dotProduct,smul_eq_mul] at x
  have g := (mul_eq_zero.mp x).resolve_left n
  have l : (r - r i • f) ⬝ᵥ z = 0 := by rw [sub_dotProduct,smul_dotProduct,g,y,smul_zero,sub_zero]
  obtain ⟨t,s,h⟩ := p z (a*v+b*r i) b k g l (by
    intro j d
    rw [eq j d]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring)
  rw [h,zero_mul,add_zero] at s
  exact ⟨t,(mul_eq_zero.mp s).resolve_right n,h⟩

theorem Power.rebase (p : Power m B i f) (u : f i = 1) (x : f j ≠ 0) :
    Power m B j (divided j f) := by
  intro r n g
  have d : r - r i • f ≠ 0 := by
    intro y
    have h := congrFun (sub_eq_zero.mp y) j
    rw [g,Pi.smul_apply,smul_eq_mul] at h
    have q := (mul_eq_zero.mp h.symm).resolve_right x
    exact n ((sub_eq_zero.mp y).trans (by rw [q,zero_smul]))
  have b := p _ d (by simp [u])
  obtain ⟨D,k,t⟩ := (Port.pass_iff ..).mp b
  exact (Port.pass_iff ..).mpr ⟨D,k,t.rebase (inv_ne_zero x)⟩

end FastLDMI.Polar
