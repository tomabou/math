import NR53.CropWalk

/-! Embed the local part of a forest and extend its coordinates by zero outside the selected axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop.Back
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
variable {π' p' s' q' t' : J → ℤ} {f : J → F} {A' : Form F (J → F)}
  {c : ℕ} {P₂ : FamilyOut F J}

section
variable {U : Type}

def extend (e : J ↪ I) (f : J → U) (d : U) (i : I) : U :=
  if h : i ∈ Set.range e then f (Classical.choose h) else d

theorem on_image (e : J ↪ I) (f : J → U) (d : U) (j : J) :
    extend e f d (e j) = f j := by
  have h : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [extend,dite_eq_left h,e.injective (Classical.choose_spec h)]

theorem outside (e : J ↪ I) (f : J → U) (d : U) (h : a ∉ Set.range e) :
    extend e f d a = d := dite_eq_right h

theorem back (e : J ↪ I) (f : J → U) (d : U) : extend e f d ∘ e = f :=
  funext (on_image e f d)

def price (e : J ↪ I) (p : J → ℤ) := extend e p 1

theorem odd (e : J ↪ I) (g : ∀ j, s' j % 2 = 1) (a : I) : price e s' a % 2 = 1 := by
  by_cases h : a ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [price,on_image];exact g _
  rw [price,outside _ _ _ h];decide

theorem support (g : Frame e α α') : α.zone ⊆ Set.range e := by
  induction g with
  | void => exact Set.empty_subset _
  | pair j i =>
    rintro _ (rfl|rfl)
    · exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  | merge _ _ x y => exact Set.union_subset x y
  | raise _ _ h => exact h

theorem apart (g : Frame e α α') (h : Frame e β β') (d : Disjoint α'.zone β'.zone) :
    Disjoint α.zone β.zone := by
  rw [Set.disjoint_left] at d ⊢
  intro a t u
  obtain ⟨i,rfl⟩ := support g t
  exact d (g.mem.mpr t) (h.mem.mpr u)

theorem expansion (g : Frame e α α') : e '' α'.zone = α.zone := by
  ext a
  constructor
  · rintro ⟨j,v,rfl⟩
    exact g.mem.mp v
  intro u
  obtain ⟨j,rfl⟩ := support g u
  exact ⟨j,g.mem.mpr u,rfl⟩

end

/-! Lifting all realizations of a local response and both of its equality components. -/
def giveFamily (e : J ↪ I) (Q : FamilyOut F J) : FamilyOut F I :=
  fun w b x y => ∃ z t, Q w b z t ∧ push (incl F e) z = x ∧ push (incl F e) t = y

theorem give_set (e : J ↪ I) (Q : FamilyOut F J) :
    tightSet (giveFamily e Q) = (push (incl F e)).toLinearMap '' tightSet Q := by
  ext y
  constructor
  · rintro ⟨w,b,x,z,t,u,_,rfl⟩; exact ⟨t,⟨w,b,z,u⟩,rfl⟩
  · rintro ⟨t,⟨w,b,z,u⟩,rfl⟩; exact ⟨w,b,_,z,t,u,rfl,rfl⟩

theorem give_exposure (e : J ↪ I) (h : Exposure (p ∘ e) (s ∘ e) w d z z') :
    Exposure p s w d (push (incl F e) z) (push (incl F e) z') := by
  apply h.transport
  intro i
  rw [incl_axis]
  exact Exposure.atom _ _ _

theorem give_stars (g : Frame e α α') (j : J) :
    (push (incl F e)) '' stars F j α'.zone = stars F (e j) α.zone := by
  ext y
  constructor
  · rintro ⟨z,rfl|⟨i,l,d,rfl⟩,rfl⟩
    · exact .inl (map_one _)
    refine .inr ⟨e i,g.mem.mp l,fun f => d (e.injective f),?_⟩
    rw [map_mul,into,into]
  · rintro (rfl|⟨a,l,v,rfl⟩)
    · exact ⟨1,.inl rfl,map_one _⟩
    obtain ⟨i,rfl⟩ := support g l
    refine ⟨_,.inr ⟨i,g.mem.mpr l,fun f => v (congrArg e f),rfl⟩,?_⟩
    rw [map_mul,into,into]

theorem give_realizes (g : Frame e α α') (j : J)
    (h : Realizes (p ∘ e) (s ∘ e) Q₀ (stars F j α'.zone)) :
    Realizes p s (giveFamily e Q₀) (stars F (e j) α.zone) := by
  refine ⟨⟨_,_,h.empty,map_one _,map_one _⟩,?_,?_⟩
  · rintro _ _ _ _ ⟨x,y,u,rfl,rfl⟩
    exact ⟨give_exposure _ (h.bound u).1,(h.bound u).2⟩
  rw [give_set,← Submodule.map_span,h.span,Submodule.map_span]
  exact congrArg (Submodule.span F) (give_stars g j)

theorem give_raw (t : Projects e P₀ Q₀) (w : ℤ) (x : D) :
    Raw (giveFamily e Q₀) w x ↔ Raw P₀ w x := by
  rw [t]
  constructor
  · rintro ⟨_,_,z,y,q,rfl,_⟩
    exact ⟨z,⟨_,_,q⟩,rfl⟩
  rintro ⟨z,⟨_,_,a⟩,rfl⟩
  exact ⟨_,_,_,_,a,rfl,rfl⟩

end NR53.Wedge.Spin.Crop.Back
