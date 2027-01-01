import FastLDMI.Tier.Tiny.Plain

/-! # Clipping remains valid with an empty directory -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


theorem clean (a : Clipped m Y c h v) (e : EmptyOn Y c)
    (u : ∃ i, c i) (z : EmptyOn Z c) : Clipped m Z c h v := by
  induction a with
  | point => exact .point
  | pair => exact .pair
  | fork b r k ih =>
    refine .fork ?_ r fun i p => ih i p (fun _ j => e _ j.1) ⟨i,p,rfl⟩ (fun _ j => z _ j.1)
    obtain ⟨i,q⟩ := u
    intro y
    nomatch ((z i q).symm.trans (y _ q))
  | held b _ _ =>
    obtain ⟨i,q⟩ := u
    nomatch ((e i q).symm.trans (b _ q))

theorem change (h : Normal m Y c x) (e : EmptyOn Y c) (z : EmptyOn Z c) :
    Normal m Z c x :=
  fun i p => clean (h i p) (fun _ j => e _ j.1) ⟨i,p,rfl⟩ (fun _ j => z _ j.1)

theorem empty (h : Normal m Y c x) (e : EmptyOn Y c) : Normal m Bin.empty c x :=
  change h e (fun _ _ => rfl)

theorem guard (u : Stored P Y c h q M v) (e : EmptyOn Y c) (s : ℤ) :
    Guard Y c h v s := by
  induction u generalizing s with
  | point | pair => trivial
  | fork b k ih =>
    rw [Guard,if_neg]
    · exact fun i p => ih i p (fun _ j => e _ j.1) _
    intro y
    nomatch ((e _ b.center).symm.trans (y _ b.center))
  | held b _ _ => nomatch ((e _ b.center).symm.trans (b.owner _ b.center))

end
end FastLDMI.Tier.Tiny
