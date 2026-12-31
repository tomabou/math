import Rank2.Forest.ExposureFan

/-! If every fork has the same neighbors on both sides, the
closed fan exhausts the complement of its center. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

variable {X Y T V : Set (Fin m)}


theorem Tied.star (ht : Tied W)
    (hg : Good W) (hc : Star.Spread (Edge W) Set.univ) (hp : Crosses W)
    (ha : Grow W) (hf : Fork W x y r) :
    Whole W r ∧ ∀ i j, i ≠ r → j ≠ r → W i j 1 0 = 0 := by
  let X := Star.group (Forks W r) Set.univ x
  have h : Fan W r X := fan hf.left
  have hx : x ∈ X := Star.inside _ trivial
  have hy : y ∈ X := h.closed hx hf
  have hr : r ∉ X := fun he => h.adjacent _ he (hg.alternates.diag r)
  have he (t : Fin m) (hne : t ≠ r) : t ∈ X := by
    by_contra hn
    obtain ⟨u,hu,v,hv,ho⟩ := hp hf.left X hx hr ⟨x,hx,y,hy,hg.distinct hf.large⟩
      ⟨t,hn,r,hr,hne⟩
    obtain ⟨i,hi,j,hj,e,g⟩ := h.break_at hg hx hu ho
    exact g (h.extend hg ht hc ha hi hj e hv)
  refine ⟨fun i hi => h.adjacent i (he i hi),?_⟩
  intro i j hi hj
  by_contra h'
  exact h.same ht (he i hi) (he j hj) h' (hg.alternates.diag j)

theorem select_fork (hg : Good W) (hc : Star.Spread (Edge W) Set.univ)
    (hp : Crosses W) (ha : Grow W) (hm : Marked W) :
    (∃ k, Whole W k ∧ ∀ i j, i ≠ k → j ≠ k → W i j 1 0 = 0) ∨
    ∃ x y r u, Fork W x y r ∧ Edge W x u ∧ ¬Edge W y u := by
  by_cases ht : Tied W
  · obtain ⟨x,y,r,hf⟩ := hg.start hc hm
    exact Or.inl ⟨r,ht.star hg hc hp ha hf⟩
  unfold Tied at ht
  push Not at ht
  exact Or.inr ht

end Rank2.Expose

