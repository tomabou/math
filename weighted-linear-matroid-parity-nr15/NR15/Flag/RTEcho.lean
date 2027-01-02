import NR15.Flag.RTSensed
import NR15.Tier.YfEcho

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

theorem Audible.from_echo {Δ : Set I}
    (echo : Echo Δ L π p s B)
    (portion : ∀ i ∈ L, i ∈ Δ → i ∈ S)
    (pair : ∀ i ∈ L, i ∈ Δ → ∀ j ∈ L, R i j → j ∈ Δ)
    (meets : (∃ i ∈ S, i ∈ L) → ∃ i ∈ L, i ∈ Δ) :
    Audible R S L π p B := by
  intro y
  obtain ⟨i,h,w⟩ := meets y
  obtain ⟨X,b,z,d,f,g,q⟩ := echo ⟨i,h,w⟩
  refine ⟨X,d,?_,?_,?_,exposed g q⟩
  · exact List.ne_nil_of_mem ((f i).mpr ⟨h,w⟩)
  · intro j t k l r
    obtain ⟨u,v⟩ := (f j).mp t
    exact (f k).mpr ⟨l,pair j u v k l r⟩
  intro j t
  obtain ⟨u,v⟩ := (f j).mp t
  exact ⟨portion _ u v,u⟩

theorem refine_check {chk' : Check F I} (h : Kept chk r m α π p s P B)
    (c : ∀ t L π p s l j v B, chk t L π p s l j v B → chk' t L π p s l j v B) :
    Kept chk' r m α π p s P B := by
  induction h with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d x y => exact .merge x y d
  | raise _ pos held allow legal off cross small bound all entry u =>
    exact .raise u pos held allow legal off cross small bound all (c _ _ _ _ _ _ _ _ _ entry)
  | adjust _ o e u => exact .adjust u o e


end NR15.Flag.RT
