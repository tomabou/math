import NR53.ReplayTurn
import NR53.PrintPick
import NR53.Leaf
import NR53.SwapReal
import NR53.RecoverTags
import NR53.BadgeUse

/-! Lift the anonymous invariant to the product of the named children using only the raw exterior responses, with arbitrary admissible prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Replay
open Matrix Finset Module Skew Skew.Hubs
open scoped Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {i j : I} {S : Set H} {k a : H}
  {x z : I → F} {P : H → FamilyOut F I} {p s : I → ℤ} {T : Finset U}
variable {v : I → F} {L : Set I} {P₀ Q₀ : FamilyOut F I} {l : ℤ}
  {A : Form F (I → F)} {r : I → ℤ}

theorem product_real (u : ∀ k ∈ S, Realizes p s (P k) (stars F (R.hub k) {i | R.ofAxis i = k})) :
    Realizes p s (Join P S) (tightSet (Join P S)) :=
  ⟨.empty _,fun h => Join.bound h u,rfl⟩

theorem product_span (u : ∀ k ∈ S, Realizes p s (P k) (stars F (R.hub k) {i | R.ofAxis i = k})) :
    Submodule.span F (tightSet (Join P S)) = blends F (virtuals R) S := by
  rw [join_span]
  exact swap_parts (fun k h => by rw [leaves_set];exact (u k h).span)

theorem switch_raw (e : Spin.Parallel P₀ Q₀) :
    Related Q₀ (Spin.installed P₀ p A j v) (Spin.single j v A) := by
  intro w z
  rw [Spin.installed_raw]
  exact exists_congr (fun y => and_congr (e w y) Iff.rfl)

theorem lift_raw (e : Spin.Parallel P₀ Q₀) :
    Spin.Parallel (Spin.installed P₀ p A j v) (Spin.installed Q₀ p A j v) := by
  intro w z
  exact (switch_raw e w z).trans (Spin.installed_raw w z).symm

theorem locate (e : Spin.Parallel P₀ Q₀) (h : Located P₀ L) : Located Q₀ L := by
  intro w b x y m
  obtain ⟨_,_,v⟩ := (e w x).mpr ⟨b,y,m⟩
  exact h v

theorem branch_eq (b : D.B = tightMatrix p A) (c : D.c = Spin.atPrice p j v) (R : Hubs D H) :
    branch R j D.c = Spin.peak p A j v := by
  have u : matrixForm D.form = exactForm p A := by
    suffices ∀ (B : Matrix I I F) (t : Alt B), B = tightMatrix p A →
        matrixForm t = exactForm p A from this _ _ b
    rintro _ _ rfl
    rfl
  rw [branch,c,u]
  rfl

theorem recover_span (u : ∀ k ∈ S, Realizes p s (P k) (stars F (R.hub k) {i | R.ofAxis i = k}))
    (o : ∀ i, s i % 2 = 1) (m : Legal p s A) (g : Allowed p s j v)
    (b : D.B = tightMatrix p A) (c : D.c = Spin.atPrice p j v)
    (e : Spin.Parallel P₀ (Join P S)) (t : 0 < l)
    (h : Realizes (stretch p j l) s (Spin.installed P₀ p A j v) (stars F j (domain R S))) :
    (blends F (virtuals R) S).map (branch R j D.c) =
      Submodule.span F (stars F j (domain R S)) := by
  rw [branch_eq b c,← product_span u]
  exact Spin.earlier_span o m g t (product_real u) (switch_raw e) h

/-! A local mount has the specified raw response and star for every positive length. A reported witness uses only labels from the named children. -/
section
open Recover
variable {K : Type} [DecidableEq K] {Q : H → Tagged F I K}
  {Q₁ : I → Tagged F I K} {Y : Set I}
namespace Localized
variable (d : Localized R S j) (b : D.B = tightMatrix p A) (c : D.c = Spin.atPrice p j v)

include d

theorem unit : mount d.block (R.ofAxis j) j v A Q ∅ 0 0 1 1 := by
  refine ⟨1,1,Use.empty _,?_,branch_one _ _ _⟩
  simp [Form.one]

theorem trace (e : ∀ k ∈ S, ∃ i ∈ Y, R.ofAxis i = k ∧ Q k = Q₁ i) :
    Takes (Use Q₁ Y) (mount d.block (R.ofAxis j) j v A Q) (Spin.single j v A) := by
  rintro J w b x r ⟨z,c,m,rfl,_⟩
  rw [d.family] at m
  exact ⟨z,⟨_,_,m.shift_owner (g:=R.ofAxis) e⟩,rfl⟩

include b c

theorem underlying :
    forget (mount d.block (R.ofAxis j) j v A Q) =
      Spin.installed (Join (fun k => forget (Q k)) S) p A j v := by
  rw [forget_mount,parent,d.family,d.row,branch_eq b c]
  rfl

theorem same_raw (e : Spin.Parallel P₀ (Join (fun k => forget (Q k)) S)) :
    Spin.Parallel (Spin.installed P₀ p A j v) (forget (mount d.block (R.ofAxis j) j v A Q)) := by
  rw [d.underlying b c]
  exact lift_raw e

theorem all_real (o : ∀ i, s i % 2 = 1) (m : Legal p s A) (g : Allowed p s j v)
    (u : ∀ k ∈ S, Realizes p s (forget (Q k)) (stars F (R.hub k) {i | R.ofAxis i = k}))
    (t : 0 < l) :
    Realizes (stretch p j l) s (forget (mount d.block (R.ofAxis j) j v A Q))
      (stars F j (domain R S)) := by
  rw [d.underlying b c]
  apply Spin.installed_valid o m g (product_real u) _ t
  rw [product_span u,← branch_eq b c R]
  exact d.full

end Localized
end

end NR53.Wedge.Replay
