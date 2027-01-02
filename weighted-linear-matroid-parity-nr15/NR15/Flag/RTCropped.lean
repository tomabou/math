import NR15.Flag.RTAudible
import NR53.TieLabLiftRestore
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


open NR15.Flag.RT
variable {R : I → I → Prop} {R' : J → J → Prop} {S : Set I} {S' : Set J}


theorem route_term (F : Type) [Field F] (e : J ↪ I) (l : List J) :
    push (incl F e) (term F l) = term F (l.map e) := by
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    change push (incl F e) (gen F (axis F i) * term F l) =
      gen F (axis F (e i)) * term F (l.map e)
    rw [map_mul,push_gen,incl_axis,ih]

theorem local_list (X : List I) (y : ∀ i ∈ X, i ∈ Set.range e) :
    ∃ Y : List J, Y.map e = X := by
  induction X with
  | nil => exact ⟨[],rfl⟩
  | cons i X ih =>
    obtain ⟨j,rfl⟩ := y i List.mem_cons_self
    obtain ⟨Y,rfl⟩ := ih (fun k t => y k (List.mem_cons_of_mem _ t))
    exact ⟨j::Y,rfl⟩

theorem cropped_audible (h : Audible R S α.zone π p B)
    (d : Tracks e B G) (f : Frame e α α') (u : α.zone ⊆ Set.range e)
    (a : ∀ i j, R' i j → R (e i) (e j)) (c : ∀ i, i ∈ S' ↔ e i ∈ S) :
    Audible R' S' α'.zone (π ∘ e) (p ∘ e) G := by
  rintro ⟨i,l,w⟩
  obtain ⟨X,n,y,q,v,b⟩ := h ⟨e i,(c i).mp l,f.mem.mp w⟩
  obtain ⟨Y,rfl⟩ := local_list X (fun i l => u (v i l).2)
  refine ⟨Y,n.of_map _,fun g => y (by rw [g];rfl),?_,?_,?_⟩
  · intro j x k l r
    obtain ⟨z,w,g⟩ := List.mem_map.mp (q _ (List.mem_map_of_mem x) _ (f.mem.mp l) (a _ _ r))
    exact e.injective g ▸ w
  · intro j x
    exact ⟨(c _).mpr (v _ (List.mem_map_of_mem x)).1,f.mem.mpr (v _ (List.mem_map_of_mem x)).2⟩
  rw [NR15.Height.raw,← List.map_reverse,← route_term,d,weight,List.map_map] at b
  refine b.through (fun i j t => ?_)
  rw [incl_axis] at t
  have w : j = e i := by
    by_contra z
    simp [axis,Pi.single_apply,z] at t
  rw [w]
  exact le_rfl

end NR53.Wedge.Spin.Crop.Back
