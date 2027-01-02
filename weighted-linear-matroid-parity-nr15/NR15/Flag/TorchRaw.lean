import NR15.Flag.TorchFollow
import NR15.Flag.RidgeSpan
/-! The final dual row is correct on all original real axes of
the target. No inverse is evaluated by the numerical program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

variable {B : Plan F} (b : Certified x s E p₀ B)
    (sample : ∀ Z, φ (E (atDepth q c) Z) = Z (hub p₀ q))
local notation "want₀" => ((B,q.val,c) : Want F)
local notation "row₀" => (scanAt want₀)

namespace Certified

open NR15.Root NR53.Branched.Rescan.Period
variable {K : Type} {τ : Reprice.Task K N} {f : Fin m → K}
    {A : Matrix (Fin N) (Fin N) F} {u : Alt A}
    {pay : Fin m → ℤ} {Y : Publication F N (Fin m)}
    (w : Tide x A τ f pay s Y u E 0) (d : Bound.Broad N x)

include w d in
theorem real_exit (e : i₀ ∈ Fold.Core p₀ q₀)
    (v : ∀ r : Slot x, i₀ ∈ Body p₀ r → time r ≤ time q₀) :
    E (bot q₀+1) (axis F i₀) = axis F i₀ := by
  by_cases h : Level.depth x i₀.val ≤ bot q₀+1
  · exact w.stop _ (Nat.zero_le _) _ h
  obtain ⟨j,l⟩ := (Level.layers p₀.own p₀.order (bot q₀+1)).covers i₀ (le_of_not_ge h)
  apply w.fixed p₀ d l
  intro k
  obtain ⟨r,g,a,_⟩ := Fold.child_exists e l k
  exact (child_before g).not_ge (v r a)

include b w d sample
theorem exact (m : i₀ ∈ region p₀ q c) :
    original want₀ i₀.val = φ (axis F i₀) := by
  have t := subset p₀ q c m
  have v : q ∈ Ridge.height p₀ i₀ := mem_filter.mpr ⟨mem_univ _,t⟩
  obtain ⟨r,h,l⟩ := exists_max_image (Ridge.height p₀ i₀) time ⟨_,v⟩
  have g := (mem_filter.mp h).2
  have hi : ∀ a : Slot x, i₀ ∈ Body p₀ a → time a ≤ time r :=
    fun a e => l a (mem_filter.mpr ⟨mem_univ _,e⟩)
  have y : Above p₀ q r := by
    rcases (l _ v).eq_or_lt with e|e
    · rw [time_inj e]
      exact Above.refl _ _
    exact Above.at_axis t g ((Fold.depth p₀ q).trans (overlap t g e).1.le)
  have j := b.sent sample y
  have a : time r + 1 ≤ size B := by rw [b.length];exact time_bound r
  rw [original,b.same _ _ a le_rfl (fun _ u _ h => (show time r < _ from u).not_ge (hi _ h))]
  by_cases k : i₀ ∈ Fold.Core p₀ r
  · rw [j.1 _ k,real_exit w d k hi]
  have e : c = true ∨ q ≠ r := by
    by_cases h₀ : q = r
    · subst r
      cases c
      · exact (k m).elim
      exact Or.inl rfl
    exact Or.inr h₀
  have f := mem_sdiff.mpr ⟨g,k⟩
  rw [j.2 e i₀ f,Flood.entrant w d f]

end Certified
end NR15.Flag.Aux.Torch
