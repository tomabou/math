import NR15.Flag.RTAudible

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {i j k : I}


variable {R : I → I → Prop} {S : Set I} {chk : Check F I}

variable {π' p' : I → ℤ} {S' : Set I} {R' : I → I → Prop}

theorem Audible.restrict (h : Audible R S L π p B)
    (s : ∀ i ∈ L, i ∈ S ↔ i ∈ S')
    (r : ∀ i ∈ L, ∀ j ∈ L, R' i j → R i j) :
    Audible R' S' L π p B := by
  rintro ⟨i,y,w⟩
  obtain ⟨Y,u,v,f,g,a⟩ := h ⟨i,(s i w).mpr y,w⟩
  refine ⟨Y,u,v,?_,?_,a⟩
  · exact fun i t j e k => f i t j e (r i (g i t).2 j e k)
  exact fun i t => ⟨(s i (g i t).2).mp (g i t).1,(g i t).2⟩

theorem Audible.transfer (h : Audible R S L π p B)
    (b : Spin B) (e : Spin E) (c : Confined B L) (f : Confined E L)
    (a : ∀ i ∈ L, π i = π' i) (d : ∀ i ∈ L, p i = p' i)
    (u : ∀ i ∈ L, mat B (axis F i) = mat E (axis F i))
    (r : ∀ i ∈ L, ∀ j ∈ L, physical (form B) i j = physical (form E) i j) :
    Audible R S L π' p' E := by
  intro m
  obtain ⟨Y,y,z,t,g,w⟩ := h m
  have q : OnAxes L (term F Y.reverse) :=
    term_in (fun i l => (g i (List.mem_reverse.mp l)).2)
  have same : raw B Y = raw E Y := by
    rw [raw,raw,factor b (vac_ne c.one),factor e (vac_ne f.one),c.one,f.one]
    have v : (form B).C (term F Y.reverse) = (form E).C (term F Y.reverse) :=
      q.form_eq (fun i l j k => r i l j k)
    rw [v]
    suffices ∀ x : D, OnAxes L x → push (mat B) x = push (mat E) x by
      rw [this _ (q.contract _)]
    intro x h
    induction h with
    | unit => rw [map_one,map_one]
    | zero => rw [map_zero,map_zero]
    | add _ _ i j => rw [map_add,map_add,i,j]
    | scale r _ i => rw [map_smul,map_smul,i]
    | left v _ i => rw [map_mul,map_mul,i,basisElt,push_gen,push_gen,u _ v]
  rw [same,Rule.reweight Y π π' (fun i l => a i (g i l).2)] at w
  refine ⟨Y,y,z,t,g,?_⟩
  intro h
  exact w (reset_outside h (erase_place (f.inside (Set.Subset.refl _) q))
    (fun i l => (d i l).symm) (fun _ _ => rfl))


end NR15.Flag.RT
