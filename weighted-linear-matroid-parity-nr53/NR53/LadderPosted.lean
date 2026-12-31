import NR53.OpenMix
import NR53.LadderBridge
import NR53.DelayedReverse
import NR53.ProjectExternal

/-! P.21. Expose the last active factor of an ordered product. Its passive partner is tested against only the source and the earlier response. This contraction identity fixes all signs and also holds in characteristic two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {i j : I} {k : H}
  {V G : Type} {C : Family F I V} {S : Hubs C G}
  {x y : Ext F (I → F)} {z b c : I → F}
namespace Ladder

theorem passive (R : Hubs D H) (c b : I → F) (x : Ext F (I → F)) :
    vac (cut (dotProductEquiv F I c) ((matrixForm D.form).C (gen F b * x))) =
    (c ⬝ᵥ b) * vac ((matrixForm D.form).C x) - b ⬝ᵥ D.B *ᵥ readout R c x := by
  let B := matrixForm D.form
  let d := dotProductEquiv F I c
  change vac (cut d (B.C _)) = d b * vac (B.C x) - B.val b (firstVec (cut d (B.C x)))
  rw [B.expand,map_add,cut_gen,cut_swap d (B.val b),map_add,map_sub,map_smul,map_mul,
    vac_gen,zero_mul,sub_zero,map_neg,eval_first,smul_eq_mul,sub_eq_add_neg]

theorem expose (R : Hubs D H) (c : I → F) (u : z ⬝ᵥ b = 0)
    (p : cut (dotProductEquiv F I z) x = 0) (i : I) :
    z ⬝ᵥ readout R c (basisElt F i * gen F b * x) =
      z i * (b ⬝ᵥ D.B *ᵥ readout R c x - (c ⬝ᵥ b) * vac ((matrixForm D.form).C x)) := by
  change tested (matrixForm D.form) c z _ = _
  rw [tested_eq,cut_swap,map_neg,← Form.C_cut,basisElt,mul_assoc,cut_gen,cut_gen,p,
    dotProductEquiv_apply_apply,dot_axis,dotProductEquiv_apply_apply,u,zero_smul,mul_zero,
    sub_zero,mul_zero,sub_zero,map_smul,map_smul,map_smul,smul_eq_mul,passive R]
  ring

/-! A predecessor refers to any earlier contact before the first rank of a part. Distinct ranks within an old part need not be consecutive. -/
section
variable {A : I → Prop} {B : H → Set (Ext F (I → F))} {r : I → ℕ} {m n : ℕ}

def Active (A : I → Prop) (z : I → F) := ∀ i, z i ≠ 0 → A i
def Prior (A : I → Prop) (r : I → ℕ) (n : ℕ) (z : I → F) :=
  ∃ i, A i ∧ r i < n ∧ z i ≠ 0

def groups (R : Hubs D H) (A : I → Prop) (r : I → ℕ) (n : ℕ) : Set H :=
  {k | ∃ i, A i ∧ r i < n ∧ R.ofAxis i = k}

def Witness (R : Hubs D H) (A : I → Prop) (B : H → Set (Ext F (I → F)))
    (r : I → ℕ) (n : ℕ) (z : I → F) :=
  ∃ x ∈ blends F B (groups R A r n), z ⬝ᵥ readout R D.c x ≠ 0 ∧
    ∀ y, Active A y → ¬Prior A r n y → cut (dotProductEquiv F I y) x = 0

def Steps (R : Hubs D H) (A : I → Prop) (B : H → Set (Ext F (I → F)))
    (r : I → ℕ) (n : ℕ) :=
  ∀ i, A i → r i < n → ∃ (m : ℕ) (b : I → F),
    m ≤ r i ∧ R.ofAxis i ∉ groups R A r m ∧
    (∀ y, Active A y → y ⬝ᵥ b = 0) ∧
    basisElt F i * gen F b ∈ Submodule.span F (B (R.ofAxis i)) ∧
    (D.c ⬝ᵥ b ≠ 0 ∨ (Active A (D.B *ᵥ b) ∧ Prior A r m (D.B *ᵥ b)))

theorem earlier (d : m ≤ n) : groups R A r m ⊆ groups R A r n := by
  rintro k ⟨i,v,p,e⟩
  exact ⟨i,v,p.trans_le d,e⟩

theorem prior_mono (d : m ≤ n) (l : Prior A r m z) : Prior A r n z := by
  obtain ⟨i,v,p,e⟩ := l
  exact ⟨i,v,p.trans_le d,e⟩

theorem Witness.more (h : Witness R A B r m z) (d : m ≤ n) :
    Witness R A B r n z := by
  obtain ⟨x,l,v,p⟩ := h
  exact ⟨x,weaken (earlier d) l,v,fun y a e => p y a (fun t => e (prior_mono d t))⟩

theorem Steps.less (h : Steps R A B r n) (d : m ≤ n) : Steps R A B r m :=
  fun i v t => h i v (t.trans_le d)

theorem cut_step (i : I) (q : z i = 0) (a : z ⬝ᵥ b = 0)
    (t : cut (dotProductEquiv F I z) x = 0) :
    cut (dotProductEquiv F I z) (basisElt F i * gen F b * x) = 0 := by
  rw [basisElt,mul_assoc,cut_gen,cut_gen,t,dotProductEquiv_apply_apply,dot_axis,
    dotProductEquiv_apply_apply,a,q]
  simp

/-! P.21. Follow a first contact backwards, using a strict rank drop between different parts. The final tested factor is read by exterior contraction. Earlier witnesses can use any active rank of an earlier part. -/
theorem Steps.triangular (h : Steps R A B r n) (u : Active A z) (v : Prior A r n z) :
    Witness R A B r n z := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    obtain ⟨i,a,t,d⟩ := v
    obtain ⟨m,b,l,o,y,g,f⟩ := h i a t
    have q := l.trans_lt t
    by_cases e : Prior A r m z
    · exact (ih m q (h.less q.le) u e).more q.le
    have k : R.ofAxis i ∈ groups R A r n := ⟨i,a,t,rfl⟩
    have f₀ : ∃ x ∈ blends F B (groups R A r m),
        (b ⬝ᵥ D.B *ᵥ readout R D.c x - (D.c ⬝ᵥ b) * vac ((matrixForm D.form).C x) ≠ 0) ∧
        ∀ w, Active A w → ¬Prior A r m w → cut (dotProductEquiv F I w) x = 0 := by
      by_cases r₀ : D.c ⬝ᵥ b = 0
      · obtain ⟨w,p⟩ := f.resolve_left (not_not.mpr r₀)
        obtain ⟨x,j,mx,r⟩ := ih m q (h.less q.le) w p
        refine ⟨x,j,?_,r⟩
        rw [r₀,zero_mul,sub_zero,D.form.skew,dotProduct_comm,neg_ne_zero]
        exact mx
      · refine ⟨1,(Mix.empty _).member,?_,fun _ _ _ => cut_one _⟩
        have z₀ : readout R D.c 1 = 0 := by
          rw [readout,LinearMap.comp_apply,Form.one,response,LinearMap.comp_apply,cut_one,map_zero]
        simp [z₀,r₀]
    obtain ⟨x,j,mx,p⟩ := f₀
    have m₀ : groups R A r m ⊆ groups R A r n \ {R.ofAxis i} := by
      intro k h
      refine ⟨earlier q.le h,?_⟩
      rintro (rfl : k = R.ofAxis i)
      exact o h
    refine ⟨_,mul_blends k g (weaken m₀ j),?_,?_⟩
    · rw [expose R D.c (y z u) (p _ u e)]
      exact mul_ne_zero d mx
    · intro z u v
      exact cut_step _ (by by_contra w;exact v ⟨i,a,t,w⟩)
        (y _ u) (p _ u (fun b => v (prior_mono q.le b)))

end

/-! Every test hitting an earlier active coordinate yields an actual allowed response. At quiescence the projection of the book therefore contains the full old prefix. -/
section
variable {T : Finset U} {L L' : Set H}
variable (q : Opening R S) {f : H → G} {M : Set G} {p : I → ℤ} {u : ℤ}
variable {A : I → Prop} {r : I → ℕ} {n : ℕ}

section

def initialSpan (F : Type) [Field F] (A : I → Prop) (r : I → ℕ) (n : ℕ) :=
  Submodule.span F (axis F '' {i | A i ∧ r i < n})

structure Prefix (q : Opening R S) (f : H → G) (T : Finset U) (p : I → ℤ) (u : ℤ)
    (A : I → Prop) (r : I → ℕ) (n : ℕ) : Prop where
  parent : ∀ i, f (R.ofAxis i) = S.ofAxis i
  base : q.adj C.c = D.c
  grade : Balanced S p u
  active : ∀ i, A i → p i = u
  order : Steps (leadHubs S p u) A (ideal (R:=R) q f T p) r n

namespace Prefix
variable [Fintype U] {q} (h : Prefix (R:=R) q f T p u A r n)
include h

theorem pick (e : A i) (a : r i < n) :
    axis F i ∈ (R.W T D.c).map ((restrictAxes A).comp q.lift) := by
  apply submodule_test
  intro z v
  rw [dot_axis]
  by_contra b
  let y := restrictAxes A z
  have m : Active A y := by
    intro j t
    by_contra d
    exact t (by simp [y,restrictAxes,d])
  have t : y i ≠ 0 := by simpa [y,restrictAxes,e]
  obtain ⟨x,l,u,_⟩ := h.order.triangular m ⟨i,e,a,t⟩
  obtain ⟨w,d,p⟩ := effective q h.parent h.base h.grade l (fun _ e => h.active _ (m _ e)) u
  apply p
  rw [← restrict_dot]
  exact v _ ⟨w,d,rfl⟩

theorem lower : initialSpan F A r n ≤ (R.W T D.c).map ((restrictAxes A).comp q.lift) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨a,l⟩,rfl⟩
  exact h.pick a l

theorem posted [Fintype H] {Y : Set I} {P : Posted F I} {M : Table F H I}
    (s : Delayed.Quiet R M P Y) (a : Delayed.Allows R Y T) :
    initialSpan F A r n ≤ (Submodule.span F (P.v '' {i | P.used i})).map
      ((restrictAxes A).comp q.lift) :=
  h.lower.trans (Submodule.map_mono (s.upper a))

end Prefix

end

/-! The projection equals the prefix whenever no permitted coordinate projects beyond the cut. Unrestricted contacts with unopened, forbidden parts are allowed. -/
section

def Bound (A : I → Prop) (r : I → ℕ) (n : ℕ)
    (π : (I → F) →ₗ[F] (I → F)) (Y : Set I) :=
  ∀ j ∈ Y, π (axis F j) ∈ initialSpan F A r n

variable {π : (I → F) →ₗ[F] (I → F)} {Y : Set I}
  {P : Posted F I} {M₀ : Table F H I}

theorem initial_iff (z : I → F) :
    z ∈ initialSpan F A r n ↔ ∀ i, z i ≠ 0 → A i ∧ r i < n := by
  constructor
  · intro t
    unfold initialSpan at t
    induction t using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,v,rfl⟩ := h
      intro j e
      by_cases l : j = i
      · subst j;exact v
      exact False.elim (e (by simp [axis,l]))
    | zero => exact fun _ h => False.elim (h rfl)
    | add a b _ _ h k =>
      intro i e
      by_cases l : a i = 0
      · exact k _ (fun m => e (by simp [l,m]))
      exact h _ l
    | smul u _ _ h => exact fun i e => h _ (fun m => e (by simp [m]))
  · intro d
    rw [← columns z]
    apply Submodule.sum_mem
    intro i _
    by_cases a : z i = 0
    · simp [a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,d _ a,rfl⟩)

theorem Bound.inside (h : Bound A r n π Y) (m : Delayed.Inside Y z) :
    π z ∈ initialSpan F A r n := by
  rw [← columns z,map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases a : i ∈ Y
  · rw [map_smul];exact Submodule.smul_mem _ _ (h i a)
  simp [m i a]

theorem Bound.posted (h : Bound A r n π Y) (s : Delayed.Quiet R M₀ P Y) :
    (Submodule.span F (P.v '' {i | P.used i})).map π ≤ initialSpan F A r n := by
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,a,rfl⟩,rfl⟩
  exact h.inside (s.inside i a)

theorem Prefix.exact [Fintype U] [Fintype H] {q : Opening R S}
    (h : Prefix (R:=R) q f T p u A r n) (s : Delayed.Quiet R M₀ P Y)
    (a : Delayed.Allows R Y T) (b : Bound A r n ((restrictAxes A).comp q.lift) Y) :
    (Submodule.span F (P.v '' {i | P.used i})).map ((restrictAxes A).comp q.lift) =
      initialSpan F A r n :=
  le_antisymm (b.posted s) (h.posted s a)

end

end

end Ladder

end NR53.Wedge
