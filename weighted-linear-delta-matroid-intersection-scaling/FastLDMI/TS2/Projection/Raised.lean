import FastLDMI.TS2.Projection.Spanning

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Projection

open Compress Port
variable {V U K : Type} [DecidableEq V] [DecidableEq U] [Field K] [Fintype V] [Fintype U]
    {s : Slots V} {t : Slots U} {g : U → U} {e : U → V} {π : V → U}
    {B β : Matrix V V K} {A : Matrix U U K} {f y x : V → K} {r : U → K}
    {D R J : Finset V} {d b : Finset U} {w : V → ℕ} {p i j h : V} {k l : U}

variable {u : Record U K}

def lift (e : U → V) (r : U → K) := ∑ i : U, r i • Star.unitVec K (e i)

theorem lifted (e : U → V) (r : U → K) (y : V → K) :
    y ⬝ᵥ lift e r = (y ∘ e) ⬝ᵥ r := by
  simp [lift,dotProduct_sum,dotProduct_smul]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem lift_here (z : Function.Injective e) (r : U → K) (i : U) :
    lift e r (e i) = r i := by
  simp [lift,Finset.sum_apply,Star.unitVec,Pi.single_apply,z.eq_iff]

theorem lift_off (z : Scope e s t D) (r : U → K) (n : i ∉ D) : lift e r i = 0 := by
  simp only [lift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_eq_zero fun j _ => by simp [show i ≠ e j from fun u => n (u.symm ▸ z.here _)]

def raised (e : U → V) (π : V → U) (u : Record U K) : Record V K where
  indices := u.indices.image e
  pick i := (u.pick (π i)).image e
  vector := Matrix.of fun i => lift e (u.vector (π i))
  height i := u.height (π i)

theorem optimal (z : Scope e s t D) (p : Function.LeftInverse π e)
    (a : Optimal t (w ∘ e) (B.submatrix e e) (f ∘ e) univ k u) :
    Optimal s w B f D (e k) (raised e π u) := by
  refine ⟨z.here k,?_,fun i _ => z.sub _,?_,?_,?_⟩
  · rw [show (raised e π u).indices = u.indices.image e from rfl,a.indices,
      image_erase z.inj,z.image]
  · intro i m
    obtain ⟨l,g,rfl⟩ := mem_image.mp m
    simp only [raised,p l]
    exact z.distinct.mp (a.valid _ g)
  · intro i m y
    obtain ⟨l,g,rfl⟩ := mem_image.mp m
    change s.Success _ _ ((u.pick (π (e l))).image e) y ↔
      y ⬝ᵥ lift e (u.vector (π (e l))) ≠ 0
    rw [p l,lifted,←z.success]
    exact a.exact l g (y ∘ e)
  intro J t y h
  obtain ⟨l,rfl⟩ := z.preimage t
  obtain ⟨i,m,x,c⟩ := a.best _ (subset_univ _) _ ((z.success _ _ _ _).mpr h)
  refine ⟨e i,mem_image_of_mem _ m,?_⟩
  change y ⬝ᵥ lift e (u.vector (π (e i))) ≠ 0 ∧ _ ≤ score w ((u.pick (π (e i))).image e)
  rw [p i,lifted,z.price,z.price]
  exact ⟨x,c⟩

end Projection

end
end FastLDMI.TS2
