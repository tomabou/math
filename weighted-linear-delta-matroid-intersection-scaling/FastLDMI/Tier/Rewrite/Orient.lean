import FastLDMI.Tier.Rewrite.Start

/-! # The new tree represents the initial plane at the updated physical support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}

variable {θ : V → V} {u₀ : Store V K}


theorem restrict_all (e : V ≃ Fin m) : Span All (e : V → Fin m) :=
  ⟨e.injective,fun _ => trivial,fun i _ => ⟨e.symm i,e.apply_symm_apply i⟩⟩

theorem split_all (A : Polar.Change V K) :
    Split (lift (All : V → Prop)) (lift All) A := by
  intro i j _
  rw [lift_eq,lift_eq]; rfl

theorem horizontal (a : U → V) (L : Polar.Change V K)
    (t : Horizontal L) : Horizontal (block a L) := by
  have p := t.zero 0
  rw [slide_zero,Matrix.one_mul,Matrix.zero_mul] at p
  intro x u
  ext i
  change ((block a L) *ᵥ x) (inr i) = 0
  rw [mulVec,dotProduct]
  apply sum_eq_zero
  rintro (j|j) _
  · change pBlock L (a i) (a j) * _ = _
    rw [p,zero_apply,zero_mul]
  change _ * mom x j = 0
  rw [u,Pi.zero_apply,mul_zero]

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h

theorem full : Horizontal (fullMap z e B T v) := by
  have p : Iso (Route.rootmap z e B) :=
    h.candidate.root_price.toIso.mul (z.rotates e (t:=k) le_rfl).toIso
  apply h.pivot.horizontal_map p (h.correct.unit le_rfl)
  rw [fullMap,combine_spec p,h.full_eq]

theorem equation_top (g : Marked z e T v k u) :
    block e (fullMap z e B T v) * slide B =
      slide u.B * transport z e T v k le_rfl := by
  have w := congrArg (block (e : V → Fin m)) h.ends
  have t : (Stream.root e B).submatrix e e = B := by ext; simp [Stream.root]
  have n : (finish z e v).submatrix e e = u.B :=
    Matrix.ext fun i j => (boundary_end h g i j).symm
  rw [Sectional.block_mul (restrict_all e) (split_all _),
    Sectional.block_mul (restrict_all e) (split_all _),sub_slide (restrict_all e),
    sub_slide (restrict_all e),t,n] at w
  exact w

theorem orient {D₀ : Finset V} (g : Marked z e T v k u) (D : Finset V)
    (p : Represents (slide B * M) J D₀) :
    Represents (slide u.B * convert (transport z e T v k le_rfl) M D) J (D ∆ D₀) := by
  have i := block_iso (restrict_all e) (split_all _) h.full_price.toIso
  have a : block e (fullMap z e B T v) * (slide B * M) =
      slide u.B * convert (transport z e T v k le_rfl) M D * turn K D := by
    rw [←Matrix.mul_assoc,equation_top h g,convert]
    simp only [Matrix.mul_assoc,turn_twice,Matrix.mul_one]
  apply p.change i _ (horizontal _ _ (full h)) a
  have t := (i.mul p.1).mul (turn_iso K D)
  rwa [a,Matrix.mul_assoc,turn_twice,Matrix.mul_one] at t


end Live

end
end FastLDMI.Tier.Rewrite
