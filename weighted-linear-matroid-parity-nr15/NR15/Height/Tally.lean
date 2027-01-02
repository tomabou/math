import NR15.Height.Edge
import NR15.Height.Cuts

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}
open Finset
variable {t k₁ k₂ : ℕ}

open scoped Classical

def linked (κ : Archive F I) (cut : ℕ → Option ℤ) (i : ℕ) :=
  cut i = none ∨ ∃ j, Edge κ i j ∧ lower (cut i) (lengthAt κ i) = cut j

def tally (κ : Archive F I) (cut : ℕ → Option ℤ) (i : ℕ) :=
  meet (cut i) (beginAt κ i) (lengthAt κ i) - if linked κ cut i then 0 else 4

theorem tally_le (k : κ.Known (m+α.nodes) α.zone π p s l j v B)
    (w : Next κ cut (.stretchBy l α) m θ) :
    tally κ cut (m+α.nodes) ≤
      earn (cut (m+α.nodes)) θ (beginAt κ (m+α.nodes)) l := by
  let n := m+α.nodes
  have t : lengthAt κ n = l := k.time
  have f : linked κ cut n → cut n = none ∨ lower (cut n) l = θ := by
    rintro (b|⟨a,⟨i,c,h⟩,y⟩)
    · exact .inl b
    · right
      rw [← t,y]
      apply w i ((k.area i).mp c)
      simpa only [Structure.nodes,← Nat.add_assoc,n] using h
  change tally κ cut n ≤ earn (cut n) θ (beginAt κ n) l
  rw [tally,t,earn,gap]
  by_cases b : linked κ cut n
  · rw [ite_eq_left b,ite_eq_left (f b)]
  · rw [ite_eq_right b]
    split <;> omega

theorem sum_le_score (e : Kept κ.Known b₀ m α π p s P B)
    (w : Next κ cut α m θ) :
    ∑ i ∈ Ico m (m+α.nodes), tally κ cut i ≤ score (beginAt κ) cut α m θ := by
  induction e generalizing θ with
  | void | pair => simp [Structure.nodes,score]
  | @merge m α β _ _ _ _ _ _ _ _ g d a b =>
    rw [score,Structure.nodes,← Nat.add_assoc,← sum_Ico_consecutive _
      (Nat.le_add_right m α.nodes) (Nat.le_add_right _ β.nodes)]
    exact add_le_add (a (w.left g d)) (b w.right)
  | @raise m α _ _ _ _ _ l j _ _ _ _ _ u _ _ _ _ _ _ _ k h =>
    rw [score,Structure.nodes,← Nat.add_assoc,← sum_Ico_consecutive _
      (Nat.le_add_right m α.nodes) (Nat.le_add_right _ 1),Nat.Ico_succ_singleton,sum_singleton]
    exact add_le_add (h (before k cut)) (tally_le k w)
  | adjust _ _ _ a => exact a w

theorem tally_bound (e : Kept κ.Known b₀ 0 α π p s P B) (h : κ.count = α.nodes)
    (cut : ℕ → Option ℤ) :
    ∑ i ∈ range κ.count, tally κ cut i ≤ score (beginAt κ) cut α 0 none := by
  have u : Next κ cut α 0 none := fun _ _ _ y => by
    have := y.1; have := y.2.1; omega
  simpa [h] using sum_le_score e u


end NR15.Height
