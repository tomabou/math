import FastLDMI.Global.Press.Main

/-! # Invariance of the split cost under exact reindexing -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}

variable {p : List A → ℕ} {q : List B → ℕ} {f : A → B}
    {x : List A} {y : List B}

theorem lift_claim (z : ∀ x, p x = q (x.map f)) (h : Claim p c x n) :
    Claim q c (x.map f) n := by
  induction h with
  | one x => rw [z]; exact .one _
  | add _ _ t u => rw [List.map_append]; exact .add t u

theorem lower_claim (z : ∀ x, p x = q (x.map f)) (h : Claim q c y n)
    (v : x.map f = y) : Claim p c x n := by
  induction h generalizing x with
  | one b =>
    rw [← v,← z]; exact .one _
  | add _ _ t u =>
    obtain ⟨a,b,rfl,j,k⟩ := List.map_eq_append_iff.mp v
    exact .add (t j) (u k)

theorem cast (h : Peak p) (k : Peak q) (z : ∀ x, p x = q (x.map f)) :
    variation p c x = variation q c (x.map f) :=
  le_antisymm (Claim.le k (lift_claim z (exists_claim h c x)))
    (Claim.le h (lower_claim z (exists_claim k c _) rfl))

theorem reverse_claim (z : ∀ x, p x = p x.reverse) (h : Claim p c x n) :
    Claim p c x.reverse n := by
  induction h with
  | one x => rw [z];exact .one _
  | add _ _ t u => rw [List.reverse_append,add_comm]; exact .add u t

theorem opposite (h : Peak p) (z : ∀ x, p x = p x.reverse) :
    variation p c x.reverse = variation p c x := by
  refine le_antisymm ?_ (Claim.le h (reverse_claim z (exists_claim h c x)))
  have r := reverse_claim z (exists_claim h c x.reverse)
  rw [List.reverse_reverse] at r
  exact Claim.le h r

end
end FastLDMI.Global.Tape
