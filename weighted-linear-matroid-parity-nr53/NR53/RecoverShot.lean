import NR53.Leaf
import NR53.ReadGrade
import NR53.RatioPhysical

/-! A normalized physical response carries a specific actual coefficient, not just membership in a linear span. A passed-over child is represented separately. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

section

def blade (j : I) (d : F) (v : I → F) : Ext F (I → F) :=
  d • 1 + basisElt F j * gen F v

def Has (P : FamilyOut F I) (j : I) (d : F) (v : I → F) :=
  ∃ w b x, ∃ c : F, c ≠ 0 ∧ P w b x (c • blade j d v)

structure Shot (P : FamilyOut F I) (j : I) (z : I → F) (d : F) (v : I → F) : Prop where
  has : Has P j d v
  clear : v j = 0
  unit : z ⬝ᵥ v = 1

structure Query (p s : I → ℤ) (j : I) (L : Set I) (w b : ℤ) (z : I → F) : Prop where
  nonzero : z ≠ 0
  supported : ∀ i, z i ≠ 0 → i ∈ L ∧ i ≠ j ∧ p i = w ∧ s i = b

omit [Fintype I] in
theorem scalar (j : I) (d : F) (v : I → F) : vac (blade j d v) = d := by
  simp [blade,basisElt]

omit [Fintype I] in
theorem direction (h : v j = 0) (d : F) : response (coord F j) (blade j d v) = v := by
  simp [blade,basisElt,response_pair,coord,axis,h]
  exact Or.inr (by simp [response])

omit [Fintype I] [DecidableEq I] in
theorem Query.zero (a : Query p s j L w b z) : z j = 0 :=
  by_contra fun k => (a.supported j k).2.1 rfl

theorem tip {i : I} (u : i ∈ L) (t : i ≠ j) (r : z i ≠ 0) (p s : I → ℤ) :
    Shot (leaf F p s j L) j z 0 ((z i)⁻¹ • axis F i) := by
  refine ⟨⟨_,_,basisElt F i * basisElt F j,-z i,neg_ne_zero.mpr r,
    Or.inr ⟨i,u,t,rfl,rfl,rfl,?_⟩⟩,?_,?_⟩
  · simp only [blade,zero_smul,zero_add,map_smul,mul_smul_comm,smul_smul,
      neg_mul,mul_inv_cancel₀ r,neg_smul,one_smul,basisElt]
    rw [gen_swap,neg_neg]
  · simp [axis,Ne.symm t]
  · rw [dotProduct_smul,dot_axis,smul_eq_mul,inv_mul_cancel₀ r]

end

/-! A normalized return has exactly the requested price and side. A nonzero empty coefficient is possible only at total price and side zero. -/
section

omit [Fintype I] in
theorem confined (g : Realizes p s P (stars F j L))
    {a t : ℤ} {y : Ext F (I → F)} (h : P a t x y) {i : I}
    (v : response (coord F j) y i ≠ 0) : i ∈ L := by
  by_contra u
  have e : i ≠ j := fun eq => v (eq.symm ▸ response_zero j)
  let M := (coord F i).comp (response (coord F j))
  have m : Submodule.span F (stars F j L) ≤ LinearMap.ker M := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|⟨k,b,_,rfl⟩)
    · simp [LinearMap.mem_ker,M,response]
    · have t : i ≠ k := by rintro rfl; contradiction
      change response (coord F j) (gen F (axis F k) * gen F (axis F j)) i = 0
      rw [response_pair]
      simp [axis,e,t]
  rw [← g.span] at m
  exact v (m (Submodule.subset_span ⟨a,t,x,h⟩))

omit [DecidableEq I] in
theorem meets (u : z ⬝ᵥ v = 1) : ∃ i, z i ≠ 0 ∧ v i ≠ 0 := by
  by_contra! q
  have : z ⬝ᵥ v = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases a : z i = 0
    · rw [a,zero_mul]
    rw [q i a,mul_zero]
  exact one_ne_zero (u.symm.trans this)

structure Graded (P : FamilyOut F I) (p s : I → ℤ) (j : I) (L : Set I)
    (w b : ℤ) (d : F) (v : I → F) : Prop where
  actual : ∃ x, ∃ c : F, c ≠ 0 ∧ P (p j+w) (s j+b) x (c • blade j d v)
  support : ∀ i, v i ≠ 0 → i ∈ L ∧ i ≠ j ∧ p i = w ∧ s i = b
  zero : d ≠ 0 → p j+w = 0 ∧ s j+b = 0

theorem Shot.grade (h : Shot P j z d v) (g : Realizes p s P (stars F j L))
    (u : Query p s j L w b z) : Graded P p s j L w b d v := by
  obtain ⟨t,l,x,c,e,a⟩ := h.has
  have y := (g.bound a).1
  have n (i) (k : v i ≠ 0) : response (coord F j) (c • blade j d v) i ≠ 0 := by
    rw [map_smul,direction h.clear,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero e k
  obtain ⟨i,r,k⟩ := meets h.unit
  obtain ⟨_,_,q,m⟩ := u.supported i r
  obtain ⟨rfl,rfl⟩ := y.read_pair j i (n i k)
  rw [q,m] at a y
  refine ⟨⟨_,_,e,a⟩,?_,fun z => y.read_zero ?_⟩
  · intro l t
    have o := y.read_pair j l (n l t)
    exact ⟨confined g a (n _ t),by rintro rfl; exact t h.clear,
       add_left_cancel o.1,add_left_cancel o.2⟩
  · rw [map_smul,scalar,smul_eq_mul]
    exact mul_ne_zero e z

end

/-! A nonzero request on a full component always admits a two-terminal witness, even when it vanishes at most positions. -/
section
variable {D : Family F I U} {R : Hubs D H} [Fintype U]
  {E : R.Resolution} {k : H}

theorem virtual (h : E.full k) (f : E.row k j ≠ 0)
    (q : Query p s j {i | E.together k (R.ofAxis i)} w b z)
    (Y : Finset U) (v : ∀ i, i ∈ Y ↔ E.together k (R.tag i)) :
    ∃ T ⊆ Y, (R.inputRow (E.row k)).success z T := by
  classical
  obtain ⟨i,e⟩ := Function.ne_iff.mp q.nonzero
  obtain ⟨m,n,_,_⟩ := q.supported i e
  have a := (outward_span h f (virtuals R) (fun _ _ => rfl) (axis F i)).mpr
    ⟨fun l u => by
      have b : l ≠ i := by rintro rfl; exact u m
      simp [axis,b],by simp [axis,Ne.symm n]⟩
  rw [virtual_query R (E.row k) z {l | E.together k l} Y v]
  obtain ⟨x,t,r⟩ := a
  by_contra! no
  let M := (dotProductEquiv F I z).comp (readout R (E.row k))
  have c : blends F (virtuals R) {l | E.together k l} ≤ LinearMap.ker M := by
    apply Submodule.span_le.mpr
    exact fun y b => no y b
  have l : z ⬝ᵥ readout R (E.row k) x = 0 := c t
  have y : z ⬝ᵥ outward R j (E.row k) x = 0 := by
    rw [outward,LinearMap.comp_apply]
    simp [rebase,dotProduct_add,dotProduct_smul,dot_axis,q.zero,l]
  rw [r,dot_axis] at y
  exact e y

end

end NR53.Wedge.Recover
