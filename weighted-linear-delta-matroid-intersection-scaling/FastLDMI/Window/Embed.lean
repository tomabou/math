import FastLDMI.Window.Site

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

/- Transport the selected support, retaining a record of its image. -/
omit [DecidableEq U] in
theorem pass_embed {m : U → U} {n : V → V} {A : Matrix U U K} {a c : U → K}
    {d : Finset U} (e : U → V) (h : Function.Injective e)
    (t : ∀ i, n (e i) = e (m i)) (b : ∀ i j, A i j = B (e i) (e j))
    (u : ∀ i, a i = f (e i)) (w : ∀ i, c i = g (e i))
    (p : Complete (duplicate m A a c) d) : Complete (duplicate n B f g) (d.image e) := by
  let v := Sum.map (id : Bool → Bool) (Sum.map e e)
  have k : Function.Injective v := Function.Injective.sumMap (Function.injective_id)
    (Function.Injective.sumMap h h)
  have image : (axes (univ : Finset Bool) d).image v = axes univ (d.image e) := by
    ext i; rcases i with i|(i|i) <;> simp [v,Sum.exists,mem_image]
  unfold Complete
  rw [← image]
  refine (reg_image (A := duplicate m A a c) k ?_).mpr p
  have ptr (j : U ⊕ U) : pointer n (Sum.map e e j) = e (pointer m j) := by
    cases j
    · exact t _
    rfl
  have src (x : Bool) (i : U) : target a c x i = target f g x (e i) := by
    cases x; exact u _; exact w _
  rintro (x|x) _ (z|z) _ <;> simp only [duplicate,v,Sum.map_inl,Sum.map_inr,id_eq,ptr,b,src]

end
end FastLDMI.Gliding
