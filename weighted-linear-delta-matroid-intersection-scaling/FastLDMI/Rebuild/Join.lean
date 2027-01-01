import FastLDMI.Rebuild.Down

/-!
# Transport through a simultaneous merge

Before the downward pass the comparisons on all children have
independent alternating corrections. Diagonal restriction of the
final comparison removes them at once.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
open Bundle
variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Field K]
  {g : V → I} {A : Change V K} {P : Rep V K} {C : Changes g K}
  {B : Matrix V V K} {q r : V → ℤ}

theorem ModSlide.root (m : ModSlide q r A) (t : Horizontal A)
    (v : Sends A P) (p : Plane P) (e : Peak P r ∅) : Preserves q r A := by
  have f := e.straight p
  rw [show flipPrice r ∅ = r by ext; simp [flipPrice]] at f
  exact m.horizontal t ((Sends.quotient (straight_graph e.showAt p) v m f).sum.symm)

theorem mod_weave (h : ∀ i, ModSlide (atV g i q) (atV g i r) (C i)) :
    ModSlide q r (weave g C) := by
  have u := weave_iso g fun i => (h i).iso
  choose Z a p using h
  have y := weave_preserves g p
  rw [← weave_mul,weave_slide] at y
  have w := y.toIso.mul u.inv
  rw [Matrix.mul_assoc,mul_nonsing_inv _ u.unit,Matrix.mul_one] at w
  exact ⟨_,w.alt_slide,y⟩

def Between (g : V → I) (B : Matrix V V K) : Prop :=
  ∀ i j, g i = g j → B i j = 0

omit [Fintype I] in
theorem Between.diag (a : Between g B) (C : Changes g K) (i : I)
    (x y : H (Part g i)) :
    (slide B * weave g C) (here g i x) (here g i y) = C i x y := by
  have z (j : Part g i) (k : V) : B j.val k * weave g C (inl k) (here g i y) = 0 := by
    by_cases d : i = g k
    · rw [a _ _ (j.property.trans d),zero_mul]
    · have w := weave_off g C d (inl (⟨k,rfl⟩ : Part g (g k))) y
      change weave g C (inl k) (here g i y) = 0 at w
      rw [w,mul_zero]
  rw [← weave_at g C,Matrix.mul_apply,Fintype.sum_sum_type]
  rcases x with j|j
  · simp [slide,here,Matrix.one_apply]
  · change (∑ k, B j.val k * weave g C (inl k) (here g i y)) +
      (∑ k, (1 : Matrix V V K) j.val k * weave g C (inr k) (here g i y)) =
        weave g C (inr j.val) (here g i y)
    simp [z,Matrix.one_apply]

theorem Between.descend (a : Between g B) (u : ∀ i, Iso (C i))
    (p : Preserves q r (slide B * weave g C)) :
    (∀ i, Preserves (atV g i q) (atV g i r) (C i)) ∧ Respects (-q) q B := by
  have z (i) : Preserves (atV g i q) (atV g i r) (C i) := by
    refine ⟨u i,?_⟩
    intro x y n
    rw [← at_price,← at_price]
    exact @p.filtered (here g i x) (here g i y) (by rw [a.diag]; exact n)
  exact ⟨z,(slide_filter ..).mp (Preserves.left p (weave_preserves g z) rfl).filtered⟩

namespace Table
variable {S T : Tables g K} {D : Finset V}

theorem relate_join (h : ∀ i, Relation (T i) (S i) (cut g i D) (C i)) :
    Relation (join g T) (join g S) D (weave g C) := by
  have z (J : Finset V) (i) : cut g i (J ∆ D) = cut g i J ∆ cut g i D := by
    ext; simp [mem_symmDiff]
  constructor
  · intro J
    exact forall_congr' fun i => by rw [z,(h i).inputs]
  · intro J j
    rw [join_cap,join_cap]
    exact sum_congr rfl fun i _ => by rw [z,(h i).cap _ (j i)]
  · change weave g C * weave g _ = weave g _ * turn K D
    rw [← weave_turn g,weave_mul,weave_mul]
    exact congrArg (weave g) (funext fun i => (h i).coord)

theorem mod_join (h : ∀ i, ModSlide (T i).q (S i).q (C i)) :
    ModSlide (join g T).q (join g S).q (weave g C) := by
  apply mod_weave
  intro i; rw [join_q,join_q]; exact h i

theorem Relation.act {U W : Table V K} (z : Relation U W D A)
    (M : Change V K) {N : Change V K} (u : Iso N) :
    Relation (U.act M) (W.act N) D (M*A*N⁻¹) := by
  refine ⟨z.inputs,z.cap,?_⟩
  change _ * (N * W.map) = M * U.map * _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc N⁻¹,nonsing_inv_mul _ u.unit,
    Matrix.one_mul,Matrix.mul_assoc,z.coord,Matrix.mul_assoc]

theorem Relation.sends {U W : Table V K} (z : Relation U W D A)
    (t : Same (U.state ∅) (graph ∅ 0)) : Sends A (W.state D) := by
  have h := z.state D
  rw [show D ∆ D = ∅ by simp] at h
  exact h.trans t

end Table
end
end FastLDMI.Polar
