import NR53.BranchSpan
import NR53.SpinShear
import NR53.ReadGrade
import NR53.SwitchGuide
import NR53.PinGroup

/-! Recover the local hyperplane directly from the span of the tight exterior responses. This direction has no assumption on the chronology of a search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Replay
open Matrix Finset Module Skew Skew.Hubs
open scoped Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {i j : I} {S : Set H} {k a : H}
  {x z : I → F} {P : H → FamilyOut F I} {p s : I → ℤ} {T : Finset U}

def domain (R : Hubs D H) (S : Set H) := {i | R.ofAxis i ∈ S}
def tips (R : Hubs D H) (S : Set H) := univ.filter (fun i => R.tag i ∈ S)

theorem read_focus (j : I) (x : Ext F (I → F)) :
    response (coord F j) (focus j x) = response (coord F j) x := by
  have u : response (coord F j) (1 : Ext F (I → F)) = 0 := by simp [response]
  rw [focus_def,map_add,map_smul,u,smul_zero,zero_add,basisElt,response_pair]
  have h : coord F j (response (coord F j) x) = 0 := response_zero _
  simp [h,axis,coord]

theorem read_branch (R : Hubs D H) (j : I) (x : Ext F (I → F)) :
    response (coord F j) (branch R j D.c x) = rebase j D.c (readout R D.c x) := by
  rw [branch,LinearMap.comp_apply,read_focus,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,rebase_response]
  rfl

theorem reach (r : R.ofAxis j ∈ S) (v : D.c j = 1)
    (h : (blends F (virtuals R) S).map (branch R j D.c) =
      Submodule.span F (stars F j (domain R S)))
    (e : ∀ i, R.ofAxis i ∉ S → x i = 0) (u : D.c ⬝ᵥ x = 0) :
    x ∈ R.W (tips R S) D.c := by
  have a : basisElt F j * gen F (rebase j D.c x) ∈
      (blends F (virtuals R) S).map (branch R j D.c) := by
    rw [h]
    apply in_stars
    intro i b
    rw [rebase_other (show i ≠ j by rintro rfl; exact b r),e _ b]
  obtain ⟨y,m,w⟩ := a
  have f : readout R D.c y = x := by
    apply (Spin.shear j D.c v).injective
    change rebase j D.c _ = rebase j D.c _
    rw [← read_branch,w,basisElt,response_pair]
    have d : coord F j (rebase j D.c x) = 0 := (rebase_same _ _ _).trans u
    have g : coord F j (axis F j) = 1 := by simp [coord,axis]
    rw [d,g,zero_smul,one_smul,sub_zero]
  rw [← virtual_span R D.c S _ (by simp [tips])]
  exact ⟨y,m,f⟩

/-! Embed a single stored differential into a contact system. Every outside pair has both legs isolated, so a successful test cannot reach it. -/
section

structure Localized (R : Hubs D H) (S : Set H) (j : I) : Prop where
  pin : R.ofAxis j ∈ S
  norm : D.c j = 1
  quiet : ∀ i, R.ofAxis i ∉ S → D.c i = 0
  blank : ∀ i, R.ofAxis i ∉ S → ∀ k, D.B i k = 0
  full : (blends F (virtuals R) S).map (branch R j D.c) =
    Submodule.span F (stars F j (domain R S))

namespace Localized
variable (a₀ : Localized R S j)
include a₀

theorem inactive (h : R.ofAxis i ∉ S) (y : I → F) : (D.B *ᵥ y) i = 0 := by
  change D.B i ⬝ᵥ y = 0
  rw [show D.B i = 0 from funext (a₀.blank i h),zero_dotProduct]

theorem outside (h : R.ofAxis i ∉ S) (e : x ∈ R.W T D.c) : x i = 0 := by
  by_contra g
  obtain ⟨V,_,b⟩ := reachable x e g
  obtain ⟨w,rfl⟩ := b.hit
  let u : Ports V := (w.1,!w.2)
  have l : u ≠ w := by
    intro f
    have q : (!w.2) = w.2 := congrArg Prod.snd f
    cases t : w.2 <;> simp [t] at q
  have d : R.port V u ≠ R.port V w := fun z => l (b.inj z)
  have a : R.ofAxis (R.port V u) ∉ S := by rw [R.port_tag] at h ⊢;exact h
  have m : Test (D.B.submatrix (R.port V) (R.port V)) (D.c ∘ R.port V)
      (axis F (R.port V w) ∘ R.port V) 0 := b
  obtain ⟨t,ne⟩ := m.awake (i:=u) (a₀.quiet _ a) (by simp [axis,d])
  apply ne
  change D.B (R.port V t) (R.port V u) = 0
  have y : D.B (R.port V t) (R.port V u) = -D.B (R.port V u) (R.port V t) :=
    congrArg (fun A => A (R.port V u) (R.port V t)) D.form.transpose
  rw [y,a₀.blank _ a,neg_zero]

theorem equation (b : tips R S ⊆ T) :
    x ∈ R.W T D.c ↔ (∀ i, R.ofAxis i ∉ S → x i = 0) ∧ D.c ⬝ᵥ x = 0 := by
  constructor
  · intro h
    obtain ⟨A⟩ := R.shared_pivot
    exact ⟨fun _ m => a₀.outside m h,A.source _ (fun _ y => h _ (fun _ _ a => y _ (subset_univ _) a))⟩
  rintro ⟨e,q⟩
  have m := reach a₀.pin a₀.norm a₀.full e q
  exact fun _ y => m _ (fun _ w => y _ (w.trans b))

end Localized

end

/-! Build the local resolution of one recorded component. It is sufficient that the stored branches span a star at the head. -/
namespace Localized
variable (a₀ : Localized R S j)

def grouped (S : Set H) (k l : H) := k = l ∨ k ∈ S ∧ l ∈ S

theorem in_group (e : k ∈ S) (l : H) : grouped S k l ↔ l ∈ S :=
  ⟨by rintro (rfl|h);exact e;exact h.2,fun b => .inr ⟨e,b⟩⟩

def block (a₀ : Localized R S j) : R.Resolution where
  together := grouped S
  eqv := ⟨fun _ => .inl rfl,by rintro i k (rfl|h);exact .inl rfl;exact .inr h.symm,
    by
      intro i k l p q
      rcases p with rfl|p
      · exact q
      rcases q with rfl|q
      · exact .inr p
      exact .inr ⟨p.1,q.2⟩⟩
  full k := k ∈ S
  dark k := k ∉ S
  singleton e t := e.resolve_right (fun h => t h.1)
  same := by rintro i l (rfl|h);exact Iff.rfl;exact iff_of_true h.1 h.2
  inactive h := h
  row k := if k ∈ S then D.c else 0
  agree := by rintro i l (rfl|h);rfl;rw [ite_eq_left h.1,ite_eq_left h.2]
  supported k i h := by
    split
    next t => exact a₀.quiet i (fun u => h (.inr ⟨t,u⟩))
    rfl
  nonzero := by
    intro k u
    rw [ite_eq_left u]
    exact fun h => one_ne_zero (α:=F) (a₀.norm.symm.trans (congrFun h j))
  span x := by
    rw [a₀.equation (subset_univ _)]
    constructor
    · rintro ⟨h,b⟩
      exact ⟨fun _ k => by rwa [ite_eq_left k],fun i m _ => h i m⟩
    rintro ⟨h,b⟩
    refine ⟨fun _ e => b _ e (.inr e),?_⟩
    simpa only [ite_eq_left a₀.pin] using h _ a₀.pin
  inside := by
    intro k e x
    have m : grouped S k = (fun l => l ∈ S) := funext (fun l => propext (in_group e l))
    rw [m,ite_eq_left e]
    exact a₀.equation Subset.rfl
  source x h := ((a₀.equation (subset_univ _)).mp h).2
  initial := a₀.quiet
  pivot := by
    intro k t x _
    exact a₀.inactive (by rw [R.own];exact t) x
  silent i h x _ := a₀.inactive h x
  separate := by
    intro k h x p e z _ _
    have y : x = 0 := by
      ext i
      by_cases v : R.ofAxis i ∈ S
      · exact e _ (.inr ⟨h,v⟩)
      exact a₀.outside v p
    rw [y,mulVec_zero,dotProduct_zero]

theorem family (a₀ : Localized R S j) :
    a₀.block.together (R.ofAxis j) = (fun k => k ∈ S) :=
  funext fun k => propext (in_group a₀.pin k)

theorem row (a₀ : Localized R S j) : a₀.block.row (R.ofAxis j) = D.c := ite_eq_left a₀.pin

/-! The pivot policy suffices to retain a repeated heavy key, or the key changes from a row to a column. -/
section

include a₀
theorem plane : R.Plane (tips R S) (fun h => h ∈ S) D.c :=
  ⟨fun _ m => (mem_filter.mp m).2,fun _ => reach a₀.pin a₀.norm a₀.full⟩

theorem reuse {γ : I → Bool} (sl : Slim R γ)
    (favor : ∀ h ∈ S, R.Broad h → (∀ t ∈ S, R.Broad t → t = h) →
      D.c (R.hub h) ≠ 0 → ∃ l ∈ S, R.Broad l ∧ j = R.hub l)
    (a : Graded D.B γ Bool.not) (c : ∀ i, D.c i ≠ 0 → γ i = γ j)
    (m : k ∈ S) (f : R.Broad k) (v : R.NoInside D.B)
    (outside : ∀ i, R.ofAxis i ∈ S → γ i = true → R.ofAxis i = k) :
    j = R.hub k ∨ (γ (R.hub k) = true ∧ γ j = false) := by
  by_cases z : D.c (R.hub k) = 0
  · obtain ⟨r,i,_,t,b⟩ := a₀.plane.turn (row:=fun i => γ i = true) m f v z
      (fun i e h w => h (outside i e w))
      (fun i l p w => by simp [a _ _ p,Bool.eq_false_iff.mpr w])
    exact .inr ⟨r,(c i b).symm.trans (Bool.eq_false_iff.mpr t)⟩
  have only (t) (w : t ∈ S) (g : R.Broad t) : t = k := by
    obtain ⟨i,y,u⟩ := g.has_mark sl
    exact y.symm.trans (outside i (y.symm ▸ w) u)
  obtain ⟨l,d,g,e⟩ := favor k m f only z
  obtain ⟨i,y,u⟩ := g.has_mark sl
  exact .inl (e.trans (congrArg R.hub (y.symm.trans (outside i (y.symm ▸ d) u))))

end

end Localized

end NR53.Wedge.Replay
