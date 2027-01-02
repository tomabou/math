import NR53.RecoverTags
import NR53.UndoPrice
import NR53.TightUnique

/-! P.13. A pivot reused by the next positive group acts as the identity on the entire child star. This argument uses no divisions and works in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}
variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}
variable {G : Family F I U} {R : Hubs G H} {k : H} {f : I → F}
  {B : Form F (I → F)}

section

omit [DecidableEq D] in
theorem preserve_star (h : f j = 1) (q : ∀ i ∈ L, G.B i j = 0)
    (m : x ∈ Submodule.span F (stars F j L)) :
    branch R j f x = x := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    rcases m with rfl|⟨i,u,t,rfl⟩
    · exact branch_one _ _ _
    have v : rebase j f (axis F j) = axis F j := by simp [rebase,h,axis]
    rw [branch,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      basisElt,basisElt,Form.two,matrix_at,q i u,map_zero,add_zero,
      map_mul,push_gen,push_gen,v,rebase_axis,map_add,map_smul,
      add_mul,smul_mul_assoc,gen_self,smul_zero,add_zero]
    simpa only [or_true,ite_true,term,word,mul_one,basisElt] using focus_pair (F:=F) j i j
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add,a,b]
  | smul _ _ _ a => rw [map_smul,a]

theorem Shot.forward [Fintype U] {E : R.Resolution} {a : H}
    (t : Shot (Q k J) j z d v) (m : E.together a k)
    (h : E.row a j = 1) (q : ∀ i ∈ L, G.B i j = 0)
    (u : ∀ i ∉ L, v i = 0) :
    Shot (mount E a j f B Q J) j z d v := by
  obtain ⟨w,b,x,c,r,g⟩ := t.has
  have l : Use Q {y | E.together a y} J w b x (c • blade j d v) := by
    simpa using Use.take (Q:=Q) (S:={y | E.together a y}) (k:=k) m g (.empty _)
  have s : blade j d v ∈ Submodule.span F (stars F j L) :=
    Submodule.add_mem _ (Submodule.smul_mem _ d (Submodule.subset_span (.inl rfl))) (in_stars j L v u)
  refine ⟨⟨w,b,_,c,r,_,_,l,rfl,?_⟩,t.clear,t.unit⟩
  rw [map_smul,preserve_star h q s]

end

/-! Every repeated pivot chain has a composable lifting law for actual tagged blades. It needs only the common change in the nonpivot prices. -/
section
variable {M N : Set I} {C T : Tagged F I D} {p₁ p₂ : I → ℤ} {y₁ y₂ : I → F}

structure Extends (j : I) (A C : Tagged F I D) (p p₁ : I → ℤ) (L M : Set I) : Prop where
  sub : L ⊆ M
  change : ∃ t, ∀ i ∈ L, i ≠ j → p₁ i = p i + t
  lift : ∀ J z d v, Shot (A J) j z d v → (∀ i ∉ L, v i = 0) → Shot (C J) j z d v

namespace Extends

omit [DecidableEq D] in
theorem refl (j : I) (A : Tagged F I D) (p : I → ℤ) (L : Set I) :
    Extends j A A p p L L := by
  exact ⟨Set.Subset.rfl,⟨0,fun _ _ _ => (add_zero _).symm⟩,fun _ _ _ _ h _ => h⟩

omit [DecidableEq D] in
theorem trans (h : Extends j A C p p₁ L M) (r : Extends j C T p₁ p₂ M N) :
    Extends j A T p p₂ L N := by
  obtain ⟨u,s⟩ := h.change
  obtain ⟨t,c⟩ := r.change
  refine ⟨h.sub.trans r.sub,⟨u+t,?_⟩,?_⟩
  · intro i v g
    rw [c _ (h.sub v) g,s _ v g,add_assoc]
  · intro J z d v q f
    exact r.lift J z d v (h.lift _ _ _ _ q f) (fun i m => f i (mt (@h.sub i) m))

theorem single [Fintype U] {E : R.Resolution} {a : H} (t : E.together a k)
    (m : L ⊆ M) (h : E.row a j = 1) (q : ∀ i ∈ L, G.B i j = 0)
    (y : ∃ u, ∀ i ∈ L, i ≠ j → p₁ i = p i + u) :
    Extends j (Q k) (mount E a j f B Q) p p₁ L M :=
  ⟨m,y,fun _ _ _ _ g v => g.forward t h q v⟩

omit [DecidableEq D] in
theorem query (h : Extends j A C p p₁ L M)
    (q : Query p₁ s j M w b z) (r : y₁ ≠ 0)
    (u : ∀ i ∉ L, y₁ i = 0) (t : ∀ i ∈ L, z i = y₁ i) :
    ∃ a, Query p s j L a b y₁ := by
  obtain ⟨v,o⟩ := h.change
  refine ⟨w-v,r,fun i n => ?_⟩
  have l : i ∈ L := by_contra fun g => n (u i g)
  obtain ⟨_,e,d,g⟩ := q.supported i (by rwa [t i l])
  exact ⟨l,e,by have := o i l e; omega,g⟩

omit [DecidableEq D] in
theorem shot (h : Extends j A C p p₁ L M)
    (r : Realizes p s (forget A) (stars F j L))
    (q : Query p s j L w b y₁)
    (t : ∀ i ∈ L, z i = y₁ i) (v₀ : Shot (A J) j y₁ d v) :
    Shot (C J) j z d v := by
  have m := v₀.named r q
  have a (i) (k : i ∉ L) : v i = 0 := by_contra fun n => k (m.support i n).1
  have e : z ⬝ᵥ v = y₁ ⬝ᵥ v := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases l : i ∈ L
    · rw [t i l]
    · rw [a i l,mul_zero,mul_zero]
  exact h.lift J z d v ⟨v₀.has,v₀.clear,e.trans v₀.unit⟩ a

end Extends

end

end NR53.Wedge.Recover
