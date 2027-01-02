import NR15.Flag.RTSignal
import NR53.PrintSample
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

/-- A nonzero quoted nonscalar response of a closed, nonempty sublist
of the revised axes is enough. It need not use the full change. -/
def Audible (R : I → I → Prop) (S L : Set I) (π p : I → ℤ)
    (B : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)) : Prop :=
  (∃ i ∈ S, i ∈ L) → ∃ X : List I, X.Nodup ∧ X ≠ [] ∧
    (∀ i ∈ X, ∀ j ∈ L, R i j → j ∈ X) ∧ (∀ i ∈ X, i ∈ S ∧ i ∈ L) ∧
    Reaches p (weight π X) (raw B X)

def Listening (R : I → I → Prop) (S : Set I) (chk : Check F I) : Check F I :=
  fun t L π p s l j v B => chk t L π p s l j v B ∧ Audible R S L π (stretch p j l) B

theorem quiet (h : Kept (Listening R S chk) r m α π p s P B) : Kept chk r m α π p s P B := by
  induction h with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d x y => exact .merge x y d
  | raise _ pos held allow legal off cross small bound all entry u =>
    exact .raise u pos held allow legal off cross small bound all entry.1
  | adjust _ o e u => exact .adjust u o e

theorem last_audible (h : Kept (Listening R S κ.Known) r m α π p s P B)
    (g : m ≤ t) (d : t+1 = m+α.nodes) :
    Audible R S {i | κ.zone t i} π p B := by
  induction h with
  | void | pair => rw [Spin.Structure.nodes] at d; omega
  | @merge m α β π p s P Q B E h k e ih ik =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    intro y
    rcases lt_or_ge t (m+α.nodes) with f|f
    · obtain ⟨X,z,u,q,v,w⟩ := ih g (by omega) y
      refine ⟨X,z,u,q,v,?_⟩
      have o : OnAxes β.zoneᶜ (raw B X) :=
        h.clean.built.confined.inside (Set.disjoint_left.mp e)
          (term_in (fun i l => Set.disjoint_left.mp e
            ((quiet h).taped.span.inside t g f i (v i (List.mem_reverse.mp l)).2)))
      change Reaches _ _ (E (raw B X))
      rwa [k.clean.built.confined.fixed o]
    obtain ⟨X,z,u,q,v,w⟩ := ik f d y
    refine ⟨X,z,u,q,v,?_⟩
    have o : OnAxes α.zoneᶜ (term F X.reverse) :=
      term_in (fun i l => Set.disjoint_left.mp e.symm
        ((quiet k).taped.span.inside t f (by omega) i (v i (List.mem_reverse.mp l)).2))
    change Reaches _ _ (E (B (term F X.reverse)))
    rwa [h.clean.built.confined.fixed o]
  | @raise m α π p s P B l i z h₁ A h pos held allow legal off cross small bound all entry ih =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    obtain rfl := Nat.succ.inj d
    rw [show {i | κ.zone (m+α.nodes) i} = α.zone from Set.ext entry.1.area]
    exact entry.2
  | @adjust m α π p s π' p' s' P B h odd eq ih =>
    intro y
    obtain ⟨X,z,u,q,v,w⟩ := ih g d y
    have a (i) (l : i ∈ X) := (quiet h).taped.span.inside t g (by omega) i (v i l).2
    refine ⟨X,z,u,q,v,?_⟩
    rw [← Rule.reweight X π π' (fun i b => (eq i (a i b)).1)]
    intro e
    apply w
    apply reset_outside e (erase_place (L:=α.zone)
      (h.clean.built.confined.inside (Set.Subset.refl _)
        (term_in (fun i b => a i (List.mem_reverse.mp b)))))
    · exact fun i l => (eq i l).2.1.symm
    exact fun _ _ => rfl

end NR15.Flag.RT
