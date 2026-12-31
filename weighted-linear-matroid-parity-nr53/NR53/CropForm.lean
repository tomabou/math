import NR53.CropAxes
import NR53.CropShape

/-! Match all raw outputs of a subtree to outputs produced on retained axes. This relation follows the same leaf, merge, and lift constructors as the archive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)

def Projects (e : J ↪ I) (P₀ : FamilyOut F I) (Q₀ : FamilyOut F J) :=
  ∀ w x, Raw P₀ w x ↔ ∃ z, Raw Q₀ w z ∧ push (incl F e) z = x

theorem base (e : J ↪ I) : Projects e (neutral F I) (neutral F J) := by
  intro w x
  constructor
  · rintro ⟨_,_,rfl,rfl,rfl,rfl⟩
    exact ⟨1,⟨_,_,rfl,rfl,rfl,rfl⟩,map_one _⟩
  · rintro ⟨_,⟨_,_,rfl,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨_,_,rfl,rfl,map_one _,rfl⟩

theorem duo (e : J ↪ I) (p s : I → ℤ) (j i : J) :
    Projects e (leaf F p s (e j) {e j,e i})
      (leaf F (p ∘ e) (s ∘ e) j {j,i}) := by
  intro w x
  constructor
  · rintro ⟨_,_,r|⟨k,h,n,rfl,rfl,rfl,rfl⟩⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := r
      exact ⟨1,⟨_,_,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,map_one _⟩
    have y : k = e i := (Set.mem_insert_iff.mp h).resolve_left n
    subst k
    refine ⟨_,⟨_,_,.inr ⟨i,.inr rfl,fun v => n (congrArg e v),rfl,rfl,rfl,rfl⟩⟩,?_⟩
    rw [map_mul,into,into]
  · rintro ⟨_,⟨_,_,r|⟨k,h,n,rfl,rfl,rfl,rfl⟩⟩,rfl⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := r
      exact ⟨_,_,.inl ⟨rfl,rfl,map_one _,rfl⟩⟩
    have y : k = i := (Set.mem_insert_iff.mp h).resolve_left n
    subst k
    rw [map_mul,into,into]
    exact ⟨_,_,.inr ⟨e i,.inr rfl,fun v => n (e.injective v),rfl,rfl,rfl,rfl⟩⟩

theorem Projects.both (a : Projects e P₀ Q₀) (b : Projects e P₁ Q₁) :
    Projects e (combine P₀ P₁) (combine Q₀ Q₁) := by
  intro w x
  constructor
  · rintro ⟨_,_,w₀,b₀,w₁,b₁,x₀,y₀,x₁,y₁,u,v,rfl,rfl,rfl,rfl⟩
    obtain ⟨z,⟨d,t,g⟩,rfl⟩ := (a _ _).mp ⟨_,_,u⟩
    obtain ⟨z',⟨d',t',g'⟩,rfl⟩ := (b _ _).mp ⟨_,_,v⟩
    exact ⟨_,⟨_,_,_,_,_,_,_,_,_,_,g,g',rfl,rfl,rfl,rfl⟩,map_mul _ z z'⟩
  · rintro ⟨_,⟨_,_,w₀,b₀,w₁,b₁,x₀,y₀,x₁,y₁,u,v,rfl,rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨_,_,l⟩ := (a w₀ (push (incl F e) x₀)).mpr ⟨_,⟨_,_,u⟩,rfl⟩
    obtain ⟨_,_,r⟩ := (b w₁ (push (incl F e) x₁)).mpr ⟨_,⟨_,_,v⟩,rfl⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,l,r,rfl,rfl,map_mul _ _ _,rfl⟩

/-! Restrict a family to an injection. Dropped axes are mapped to zero by an exterior algebra map, so both the full and tight term use the same underlying operation. -/
def takeFamily (e : J ↪ I) (P₀ : FamilyOut F I) : FamilyOut F J :=
  fun w b x y => ∃ z t, P₀ w b z t ∧ push (take F e) z = x ∧ push (take F e) t = y

theorem take_set (e : J ↪ I) (P₀ : FamilyOut F I) :
    tightSet (takeFamily e P₀) = (push (take F e)).toLinearMap '' tightSet P₀ := by
  ext y
  constructor
  · rintro ⟨w,b,x,z,t,u,_,rfl⟩; exact ⟨t,⟨w,b,z,u⟩,rfl⟩
  · rintro ⟨t,⟨w,b,z,u⟩,rfl⟩; exact ⟨w,b,_,z,t,u,rfl,rfl⟩

theorem take_exposure (e : J ↪ I) (h : Exposure p s w d x y) :
    Exposure (p ∘ e) (s ∘ e) w d (push (take F e) x) (push (take F e) y) := by
  apply h.transport
  intro i
  by_cases a : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := a
    rw [take_axis]
    exact Exposure.atom _ _ _
  rw [take_out a,map_zero]
  exact .zero

theorem take_stars (a : L ⊆ Set.range e) (j : J) :
    (push (take F e)) '' stars F (e j) L = stars F j (e ⁻¹' L) := by
  ext y
  constructor
  · rintro ⟨x,u,rfl⟩
    rcases u with rfl|⟨i,l,v,rfl⟩
    · exact .inl (map_one _)
    obtain ⟨k,rfl⟩ := a l
    refine .inr ⟨k,l,fun f => v (congrArg e f),?_⟩
    simp only [basisElt,map_mul,push_gen,take_axis]
  · rintro (rfl|⟨i,l,v,rfl⟩)
    · exact ⟨1,.inl rfl,map_one _⟩
    refine ⟨_,.inr ⟨e i,l,fun g => v (e.injective g),rfl⟩,?_⟩
    simp only [basisElt,map_mul,push_gen,take_axis]

theorem take_realizes (a : L ⊆ Set.range e) (j : J)
    (h : Realizes p s P₀ (stars F (e j) L)) :
    Realizes (p ∘ e) (s ∘ e) (takeFamily e P₀) (stars F j (e ⁻¹' L)) := by
  refine ⟨⟨_,_,h.empty,map_one _,map_one _⟩,?_,?_⟩
  · rintro _ _ _ _ ⟨x,y,u,rfl,rfl⟩
    exact ⟨take_exposure _ (h.bound u).1,(h.bound u).2⟩
  rw [take_set,← Submodule.map_span,h.span,Submodule.map_span]
  exact congrArg (Submodule.span F) (take_stars a j)

/-! An embedded raw family can be recovered by projection after a lift. Both the new leading space and the exact costs then follow from the existing lift theorem. -/
theorem Projects.next (t : Projects e P₀ Q₀) (p : I → ℤ) (A : Form F V) (j : J) (v : V) :
    Projects e (installed P₀ p A (e j) v)
      (installed Q₀ (p ∘ e) (A.pull (incl F e)) j (v ∘ e)) := by
  intro w x
  rw [installed_raw w x]
  constructor
  · rintro ⟨_,g,rfl⟩
    obtain ⟨z,q,rfl⟩ := (t _ _).mp g
    exact ⟨_,(installed_raw w _).mpr ⟨_,q,rfl⟩,(step e A j v z).symm⟩
  · rintro ⟨z,q,rfl⟩
    obtain ⟨y,k,rfl⟩ := (installed_raw _ _).mp q
    exact ⟨_,(t _ _).mpr ⟨_,k,rfl⟩,step e A j v y⟩

theorem Projects.read (t : Projects e P₀ Q₀) (w : ℤ) (z : E) :
    Raw (takeFamily e P₀) w z ↔ Raw Q₀ w z := by
  constructor
  · rintro ⟨_,_,x,y,u,rfl,_⟩
    obtain ⟨v,l,rfl⟩ := (t _ _).mp ⟨_,_,u⟩
    rw [take_push]
    exact l
  intro a
  obtain ⟨_,_,p⟩ := (t _ _).mpr ⟨z,a,rfl⟩
  exact ⟨_,_,_,_,p,take_push e _,rfl⟩

theorem legal (e : J ↪ I) (a : Legal p s A) : Legal (p ∘ e) (s ∘ e) (A.pull (incl F e)) := by
  intro i j d
  change A.val (incl F e (axis F i)) (incl F e (axis F j)) ≠ 0 at d
  rw [incl_axis,incl_axis] at d
  exact a _ _ d

theorem Projects.raise (t : Projects e P₀ Q₀) (a : L ⊆ Set.range e)
    (odd : ∀ i, s i % 2 = 1) (u : Legal p s A) (g : Allowed p s (e j) v)
    (c : Realizes (p ∘ e) (s ∘ e) Q₀ (tightSet Q₀))
    (d : 0 < l) (f : Realizes (stretch p (e j) l) s (installed P₀ p A (e j) v)
      (stars F (e j) L)) :
    Realizes (stretch (p ∘ e) j l) (s ∘ e)
      (installed Q₀ (p ∘ e) (A.pull (incl F e)) j (v ∘ e)) (stars F j (e ⁻¹' L)) := by
  have y := take_realizes a j f
  rw [stretch_at] at y
  have k : Allowed (p ∘ e) (s ∘ e) j (v ∘ e) := fun _ m => g _ m
  refine installed_valid (fun i => odd (e i)) (legal e u) k c ?_ d
  apply earlier_span (fun i => odd (e i)) (legal e u) k d c _ y
  intro w x
  rw [(t.next p A j v).read,installed_raw w x]

/-! Projecting the root form gives exactly the retained principal submatrix after every descendant operation. -/
theorem at_entry (e : J ↪ I) (A : Form F V) (i k : J) :
    (A.pull (incl F e)).val (axis F i) (axis F k) = A.val (axis F (e i)) (axis F (e k)) := by
  change A.val (incl F e (axis F i)) (incl F e (axis F k)) = _
  rw [incl_axis,incl_axis]

theorem Frame.blank (g : Frame e α α') (c : Blank α H) :
    Blank α' (H.pull (incl F e)) := by
  intro i k u
  rw [at_entry,c _ _ (g.together.mp u)]

theorem Frame.off (g : Frame e α α') (u : ∀ i ∉ α.zone, A.val (axis F i) = 0) :
    ∀ i ∉ α'.zone, (A.pull (incl F e)).val (axis F i) = 0 := by
  intro i d
  apply row_zero
  intro k
  rw [at_entry,u _ (g.mem.not.mp d)]
  rfl

theorem Tracks.forest (g : Tracks e B G) (H : Form F V) :
    forestForm (H.pull (incl F e)) G = (forestForm H B).pull (incl F e) := by
  apply form_ext
  intro i k
  rw [at_entry]
  have a (z : E) :
      vac (H.C (B (push (incl F e) z))) = vac ((H.pull (incl F e)).C (G z)) := by
    rw [g,H.natural,vac_push]
  change vac ((H.pull (incl F e)).C (G (basisElt F i * basisElt F k))) /
    vac ((H.pull (incl F e)).C (G 1)) =
    vac (H.C (B (basisElt F (e i) * basisElt F (e k)))) / vac (H.C (B 1))
  rw [← a,← a,map_mul,into,into,map_one]

theorem Tracks.physical (g : Tracks e B G) (H : Form F V) :
    Spin.physical (forestForm (H.pull (incl F e)) G) =
      (Spin.physical (forestForm H B)).submatrix e e := by
  ext i j
  rw [g.forest]
  exact at_entry e (forestForm H B) i j

end NR53.Wedge.Spin.Crop
