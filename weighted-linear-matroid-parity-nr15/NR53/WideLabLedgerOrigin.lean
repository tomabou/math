import NR53.WideLabPanelComplete
import NR53.CropForm

/-! Projection of every selected response preserves the exact list of participating sockets. -/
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
open Deferred Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ : Set V₀} {J₀ : Finset R₀} {X : List I} {Y : List J} {Δ : Set I}

theorem central_take (e : J ↪ I) (h : ∀ x, x*y = y*x) (z : E) :
    z * push (take F e) y = push (take F e) y * z := by
  have u := congrArg (push (take F e)) (h (push (incl F e) z))
  rwa [map_mul,map_mul,take_push] at u

theorem return_take (p : L ⊆ Set.range e) (h : OnAxes L x) :
    push (incl F e) (push (take F e) x) = x := by
  induction h with
  | unit => simp
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | scale r _ a => rw [map_smul,map_smul,a]
  | @left x i u _ a =>
    obtain ⟨i,rfl⟩ := p u
    rw [map_mul,map_mul,a,basisElt,push_gen,take_axis,push_gen,incl_axis]

theorem tracks_take (g : Tracks e B G) (u : L ⊆ Set.range e)
    (h : OnAxes L x) : push (take F e) (B x) = G (push (take F e) x) := by
  conv_lhs => rw [← return_take u h,g,take_push]

def takeTags (e : J ↪ I) (Θ : V₀ → Tagged F I R₀) : V₀ → Tagged F J R₀ :=
  fun j J => takeFamily e (Θ j J)

theorem take_every (e : J ↪ I) (h : Every Θ S₀ J₀ y) :
    Every (takeTags e Θ) S₀ J₀ (push (take F e) y) := by
  induction h with
  | empty => rw [map_one];exact .empty
  | more h a c _ k =>
    rw [map_mul]
    exact .more h ⟨_,_,a,rfl,rfl⟩ (central_take e c) k

/-! The source word of a supported label set is transported without dropping or duplicating any live coordinate. -/
theorem transfer_list (e : J ↪ I) (X : List I) (u : ∀ i ∈ X, i ∈ Set.range e) :
    ∃ Y, List.map e Y = X := by
  induction X with
  | nil => exact ⟨[],rfl⟩
  | cons i X ih =>
    obtain ⟨j,rfl⟩ := u _ (List.mem_cons_self ..)
    obtain ⟨l,rfl⟩ := ih (fun k g => u k (List.mem_cons_of_mem _ g))
    exact ⟨j::l,rfl⟩

theorem transfer_word (e : J ↪ I) (Y : List J) :
    term F (Y.map e) = push (incl F e) (term F Y) := by
  induction Y with
  | nil => simp [term,word]
  | cons i Y ih =>
    simp only [term,List.map_cons,word,map_mul,push_gen,incl_axis] at *
    rw [ih]

theorem transfer_origin (u : L ⊆ Set.range e) (d : Tracks e B G)
    (h : Origin L Δ B x X) :
    ∃ Y, Origin (e ⁻¹' L) (e ⁻¹' Δ) G (push (take F e) x) Y := by
  obtain ⟨Y,rfl⟩ := transfer_list e X (fun i t => u (h.inside i t))
  refine ⟨Y,h.nodup.of_map _,?_,?_,?_,?_⟩
  · exact fun i m => h.inside _ (List.mem_map.mpr ⟨i,m,rfl⟩)
  · intro i
    rw [Set.mem_preimage,← h.labels]
    simp only [List.mem_map,e.injective.eq_iff,exists_eq_right]
  · have q := central_take e h.central
    rw [← List.map_reverse,transfer_word,take_push] at q
    exact q
  rw [h.equation,← List.map_reverse,transfer_word,d,take_push]

end NR53.Wedge.Spin.Crop
