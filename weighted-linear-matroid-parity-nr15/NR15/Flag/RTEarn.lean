import NR15.Flag.RTMotion
import NR15.Flag.RTAward

/-! A marked path admits a bound simultaneous in all thresholds. -/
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

variable {S : Finset ℤ} {i j k : I} {v : I → F} {h : v j = 1}

theorem registered (h : Built r α π p s P B) (o : ∀ i, s i % 2 = 1)
    (u : Pick α X) (S : Finset ℤ) (a : ℤ) :
    Bound S a p (5*weight π X) (wipe (raw B X)) := by
  obtain ⟨_,q⟩ := (h.reads (weight π X) (weight s X) (raw B X)).mpr ⟨_,u,rfl,rfl,rfl⟩
  exact (initial (h.good.sound.bound q).1 o (mod_two _ o _ (even u)) a S).clean

theorem carry (h : Kept κ.Known r m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (u : Pick α X) (g : i ∈ X) (S : Finset ℤ) :
    Bound S (age κ i (m+α.nodes)) p
      (5*weight π X - earnAt κ S i X m (m+α.nodes)) (wipe (raw B X)) := by
  induction h generalizing X with
  | void => cases u; simp at g
  | @pair m _ _ _ _ _ t w e =>
    have h := Built.pair (r:=r) (F:=F) t w e
    simpa [Spin.Structure.nodes,earnAt] using registered h o u S (age κ i m)
  | @merge m α β π p s P Q B E h k d ih ik =>
    cases u with
    | @both _ _ X Y a b =>
      by_cases f : X = []
      · subst X
        rw [join h.clean.built.confined k.clean.built.confined d a b,raw_nil h.clean.built.confined,
          one_mul,List.nil_append,Spin.Structure.nodes,← Nat.add_assoc]
        rw [List.nil_append] at g
        have z := apart_marks h g (fun u => Set.disjoint_left.mp d u (b.belongs _ g)) S i
        have e := ik o b g
        unfold earnAt at *
        rw [←sum_Ico_consecutive _ (Nat.le_add_right m α.nodes) (Nat.le_add_right _ β.nodes),
          z,zero_add]
        exact e
      by_cases t : Y = []
      · subst Y
        rw [join h.clean.built.confined k.clean.built.confined d a b,raw_nil k.clean.built.confined,
          mul_one,List.append_nil,Spin.Structure.nodes,← Nat.add_assoc]
        rw [List.append_nil] at g
        have r : i ∉ β.zone := fun u => Set.disjoint_left.mp d (a.belongs _ g) u
        have z := apart_marks k g r S i
        have e := ih o a g
        unfold earnAt at *
        rw [apart_age k r,←sum_Ico_consecutive _ (Nat.le_add_right m α.nodes)
          (Nat.le_add_right _ β.nodes),z,add_zero]
        exact e
      rw [apart_split S i h k d a b f t,sub_zero]
      exact registered (.merge h.clean.built k.clean.built d) o (.both a b) S _
  | @raise m α π p s P B l j v r A h pos held allow legal off cross small _ _ entry ih =>
    cases u with
    | high u =>
      have a := unchanged κ S i entry g m (Nat.le_add_right _ _) u
      rw [Spin.Structure.nodes,← Nat.add_assoc,a.1,a.2,← sub_sub]
      exact (ih o u g).step legal allow o pos r
  | adjust h odd eq ih =>
    have a := ih odd u g
    have t := erase_place (raw_on h.clean.built.confined u)
    have v := a.reprice (fun j r => (eq j r).2.1)
    rw [t.masked,Rule.reweight X _ _ (fun j b => (eq j (u.belongs j b)).1)] at v
    exact v

end NR15.Flag.RT
