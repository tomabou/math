import NR53.LadderBridge
import NR53.OpenProof

/-! Extract a single local nonvanishing test from the full star inclusion. Distinct-pair selections are recovered separately from the spanning argument. -/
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
variable {T : Finset U} {L L' : Set H}

section
variable (q : Opening R S) {f : H → G} {M : Set G} {p : I → ℤ} {u : ℤ}
variable {g : G} {Y : Set (Ext F (I → F))} {J : Set I}

def out (i : I) := response (coord F i)

theorem corner (i : I) (x : Ext F (I → F)) : out i (focus i x) = out i x := by
  have e : response (coord F i) (1 : Ext F (I → F)) = 0 := by
    rw [response,LinearMap.comp_apply,cut_one,map_zero]
  have q : coord F i (axis F i) = 1 := by simp [coord,axis]
  rw [out,focus_def,map_add,map_smul,e,smul_zero,zero_add,basisElt,response_pair,q,one_smul,
    show coord F i (response (coord F i) x) = 0 from response_zero i,zero_smul,sub_zero]

theorem unchanged (a : Exposure p 0 0 0 x y) (b : Exposure p 0 0 0 x (focus i x)) :
    out i y = out i x := by
  rw [← corner i y,a.focus_unique b,focus_fixed,corner]

theorem on_group (a : OnAxes J x) (q : i ∈ J) (m : out i x j ≠ 0) :
    j ∈ J ∧ j ≠ i := by
  have e : (coord F i).comp (mask F J) = coord F i := by
    ext z; simp [coord,mask,restrictAxes,q]
  have t : mask F J (out i x) = out i x := by
    rw [out,response,LinearMap.comp_apply,← first_push,← e,← cut_push,a.masked,e]
  refine ⟨?_,fun h => m (by subst j;exact response_zero _)⟩
  by_contra v
  exact m (by rw [← t];simp [mask,restrictAxes,v])

theorem local_test (d : i ≠ j) (l : j ∈ J)
    (h : Submodule.span F (stars F i J) ≤ Submodule.span F (leadingSet p Y))
    (v : ∀ x ∈ Y, Exposure p 0 0 0 x (focus i x)) (r : z j ≠ 0) :
    ∃ x ∈ Y, z ⬝ᵥ out i x ≠ 0 := by
  have m : basisElt F i * basisElt F j ∈ Submodule.span F (leadingSet p Y) := by
    rw [basisElt,gen_swap]
    exact h (Submodule.neg_mem _ (Submodule.subset_span (.inr ⟨j,l,Ne.symm d,rfl⟩)))
  by_contra! t
  have w : Submodule.span F (leadingSet p Y) ≤
      LinearMap.ker ((dotProductEquiv F I z).comp (out i)) := by
    apply Submodule.span_le.mpr
    rintro y ⟨x,u,e⟩
    change z ⬝ᵥ out i y = 0
    rw [unchanged e (v _ u),t _ u]
  have e : z ⬝ᵥ out i (basisElt F i * basisElt F j) = 0 := w m
  rw [out,basisElt,basisElt,response_pair] at e
  exact r (by simpa [coord,axis,d] using e)

end

/-! Choose at most one pair per child slot and remember the whole product. The grant can be enlarged after a test has been selected. -/
def Distinct (R : Hubs D H) (L : Set H) (T : Finset U) :=
  ∀ i ∈ T, R.tag i ∈ L ∧ ∀ j ∈ T, R.tag i = R.tag j → i = j

theorem grant_mono {P : Finset U} (t : T ⊆ P) (m : Mix (choices R T) L x) :
    Mix (choices R P) L x := by
  induction m with
  | empty => exact .empty _
  | take u q _ h =>
    refine .take u ?_ h
    rcases q with e|⟨i,p,s,t'⟩
    · exact .inl e
    · exact .inr ⟨i,t p,s,t'⟩

theorem grant (m : Mix (virtuals R) L x) :
    ∃ T, Distinct R L T ∧ Mix (choices R T) L x := by
  induction m with
  | empty => exact ⟨∅,fun _ a => False.elim (notMem_empty _ a),.empty _⟩
  | @take L k x y u e m ih =>
    obtain ⟨T,g,r⟩ := ih
    rcases e with rfl|⟨i,rfl,rfl⟩
    · exact ⟨T,fun _ a => ⟨(g _ a).1.1,(g _ a).2⟩,.take u (.inl rfl) r⟩
    refine ⟨insert i T,?_,.take u (.inr ⟨i,mem_insert_self ..,rfl,rfl⟩)
      (grant_mono (subset_insert ..) r)⟩
    intro j t
    rcases mem_insert.mp t with rfl|b
    · refine ⟨u,?_⟩
      intro l h e
      exact (mem_insert.mp h).elim Eq.symm fun p => False.elim ((g _ p).1.2 e.symm)
    refine ⟨(g _ b).1.1,?_⟩
    intro l h e
    rcases mem_insert.mp h with rfl|p
    · exact False.elim ((g _ b).1.2 e)
    exact (g _ b).2 _ p e

/-! Remove the constant term using the empty choice. The remaining term is exactly one active coordinate wedged with a passive vector. -/
section
variable (q : Opening R S) {f : H → G} {M : Set G} {p : I → ℤ} {u : ℤ}
variable {g : G} {Y : Set (Ext F (I → F))} {J : Set I}

theorem one (f : H → G) (T : Finset U) (p : I → ℤ) (t : G) :
    (1 : Ext F (I → F)) ∈ ideal (R:=R) q f T p t :=
  ⟨1,⟨1,.empty _,q.separates.one⟩,.nil⟩

theorem isolate (a : Mix (choices R T) {h | f h = g} x)
    (d : Exposure p 0 0 0 (q.send x) (focus i (q.send x))) :
    basisElt F i * gen F (out i (q.send x)) ∈ Submodule.span F (ideal (R:=R) q f T p g) := by
  have b : focus i (q.send x) ∈ Submodule.span F (ideal (R:=R) q f T p g) :=
    Submodule.subset_span ⟨_,⟨x,a,rfl⟩,d⟩
  have e := Submodule.sub_mem _ b (Submodule.smul_mem _ (vac (q.send x))
    (Submodule.subset_span (one q f T p g)))
  rw [focus_def,add_sub_cancel_left] at e
  exact e

theorem pair_term (m : Mix (choices R T) {h | f h = g} x)
    (e : q.send x = basisElt F i * basisElt F j) (a : p i + p j = 0) :
    basisElt F i * gen F (axis F j) ∈ Submodule.span F (ideal (R:=R) q f T p g) := by
  exact Submodule.subset_span ⟨_,⟨x,m,e⟩,
    ((Exposure.atom p 0 i).product (Exposure.atom p 0 j)).change a (zero_add _)⟩

/-! A single granted local choice suffices for a disappearing component. The test row is arbitrary and may be supplied by the old parent. -/
section
variable {A : I → Prop}

def Local (q : Opening R S) (f : H → G) (p : I → ℤ) (g : G) (i : I)
    (T : Finset U) (b : I → F) :=
  ∀ T' : Finset U, T ⊆ T' →
    basisElt F i * gen F b ∈ Submodule.span F (ideal (R:=R) q f T' p g)

theorem opened
    (h : Submodule.span F (stars F i {j | S.ofAxis j = g}) ≤
      Submodule.span F (leadingSet p (Opening.pieces q f g)))
    (v : ∀ x ∈ Opening.pieces q f g, Exposure p 0 0 0 x (focus i x))
    (u : ∀ x ∈ Opening.pieces q f g, OnAxes {j | S.ofAxis j = g} x)
    (a : S.ofAxis i = g) (l : S.ofAxis j = g) (d : i ≠ j) (r : z j ≠ 0) :
    ∃ (T : Finset U) (b : I → F), Distinct R {k | f k = g} T ∧
      (∀ j, b j ≠ 0 → S.ofAxis j = g ∧ j ≠ i) ∧ z ⬝ᵥ b ≠ 0 ∧
      Local (R:=R) q f p g i T b := by
  obtain ⟨y,e,w⟩ := local_test d l h v r
  obtain ⟨x,t,rfl⟩ := e
  have m : q.send x ∈ Opening.pieces q f g := ⟨x,t,rfl⟩
  obtain ⟨T,b,e⟩ := grant (R:=R) t
  exact ⟨T,out i (q.send x),b,fun _ u' => on_group (u _ m) a u',w,
    fun _ d => isolate q (grant_mono d e) (v _ m)⟩

end

end

end Ladder

end NR53.Wedge
