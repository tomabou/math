import NR15.Flag.RTEcho
import NR15.Tier.YmEcho
import NR53.ContactProduct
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

open Spin.Deferred
variable {A₀ A₁ : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}

theorem Reaches.image (h : Reaches p w (B x)) (a : Rewind.Moves B E q p 0)
    (o : B 1 = 1) : Reaches q w x := by
  intro t
  apply h
  have b := wipe_leading (a t)
  rw [map_zero,map_zero,add_zero] at b
  have y : wipe (B (wipe x)) = wipe (B x) := by
    conv_lhs => rw [wipe_eq x,map_sub,map_smul,o,map_sub,map_smul,wipe_one,smul_zero,sub_zero]
  rwa [y] at b

theorem Audible.trim (h : Audible R S L π p A₀)
    (link : Link L A₀ A₁ B Z X)
    (a : Rewind.Moves (rewind B X) (rewind E X) q p w)
    (m : Exactly ∅ L Z) (t : weight π Z = w) :
    Audible R S L (twist Z π) q A₁ := by
  have y : Z = [] := by
    by_contra b
    obtain ⟨i,v⟩ := List.exists_mem_of_ne_nil _ b
    exact ((m i).mp v).2
  subst Z
  have e : ∀ x, A₀ x = rewind B X (A₁ x) := fun _ => link.equation _
  have r := e 1
  rw [link.old.one,link.fresh.one] at r
  rw [twist_nil]
  rw [show weight π [] = 0 from rfl] at t
  rw [← t] at a
  intro i
  obtain ⟨Y,u,v,f,g,z⟩ := h i
  refine ⟨Y,u,v,f,g,?_⟩
  unfold raw at z
  rw [e] at z
  exact z.image a r.symm

theorem Reaches.plus (h : Reaches p w x) (g : Legal p s A) :
    Reaches p w (A.C x) := by
  let J₀ : Form F (I → F) := ⟨-A.val,fun i => by simp [A.alt]⟩
  have y : A.plus J₀ = Contacts.emptyForm := by
    apply form_ext
    intro i j
    change A.val (axis F i) (axis F j) + -A.val (axis F i) (axis F j) = 0
    exact add_neg_cancel (A.val (axis F i) (axis F j))
  have z : Legal p s J₀ := by
    intro i j u
    exact g _ _ (fun t => u (by simp [J₀,t]))
  apply Reaches.contact (H:=J₀) _ z
  rwa [← Form.combine,y,Contacts.empty]

theorem Audible.contact (g : Audible R S L π p B) (v : Legal p s A)
    (m : ∀ x, E x = A.C (B x)) :
    Audible R S L π p E := by
  intro i
  obtain ⟨Y,u,w,f,z,a⟩ := g i
  refine ⟨Y,u,w,f,z,?_⟩
  rw [raw,m]
  exact a.plus v


end NR15.Flag.RT
