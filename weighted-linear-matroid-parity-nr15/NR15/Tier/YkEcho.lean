import NR15.Tier.YfEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}



def EchoingZero (Δ : Set I) (chk : Check F I) : Check F I :=
  fun t L π p s l j v B => chk t L π p s l j v B ∧ Echo Δ L π (stretch p j l) 0 B

namespace Rewind

def Bound (p : I → ℤ) (w : ℤ) (x : Wedge.Ext F (I → F)) :=
  ∃ y, Exposure p 0 w 0 x y

theorem Bound.expand (h : Bound p w x) (a : w ≤ d) : Bound p d x := by
  rcases a.eq_or_lt with rfl|a
  · exact h
  obtain ⟨y,f⟩ := h
  exact ⟨_,f.up a⟩

theorem initial (p : I → ℤ) (x : Wedge.Ext F (I → F)) : ∃ w, Bound p w x := by
  have h := entire x
  induction h with
  | unit => exact ⟨0,1,.nil⟩
  | zero => exact ⟨0,0,.zero⟩
  | add _ _ i j =>
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    obtain ⟨_,l⟩ := i.expand (le_max_left a b)
    obtain ⟨_,r⟩ := j.expand (le_max_right a b)
    exact ⟨_,_,l.add r⟩
  | scale c _ i =>
    obtain ⟨_,_,l⟩ := i
    exact ⟨_,_,l.scale c⟩
  | @left _ i _ _ h =>
    obtain ⟨_,_,l⟩ := h
    exact ⟨_,_,(l.left i).change rfl (show (0 : I → ℤ) i + 0 = 0 from add_zero _)⟩

theorem drop (h : Exposure p 0 w 0 x y) : Bound p (w-1) (x-y) := by
  replace h := h.polys
  generalize hb : (0:ℤ) = b at h
  induction h with
  | zero =>
    rw [sub_zero]
    exact ⟨0,.zero⟩
  | add _ _ i j =>
    obtain ⟨_,l⟩ := i
    obtain ⟨_,r⟩ := j
    rw [add_sub_add_comm]
    exact ⟨_,l.add r⟩
  | scale c _ i =>
    obtain ⟨_,l⟩ := i
    rw [← smul_sub]
    exact ⟨_,l.scale c⟩
  | leaf X _ m v =>
    split
    · rw [sub_self]; exact ⟨0,.zero⟩
    rw [sub_zero]
    have a : Bound p (weight p X) (term F X) :=
      ⟨_,(Exposure.of_term (F:=F) p 0 X).change rfl (v.trans hb.symm)⟩
    exact a.expand (by omega)

end Rewind
end NR15.Tier.Track
