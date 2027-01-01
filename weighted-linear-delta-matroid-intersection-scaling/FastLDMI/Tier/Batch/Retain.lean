import FastLDMI.Tier.Batch.Align

/-! # Replacing a bank preserves all local invariants -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}


variable {Z : Bin V K} {C : V → Prop} {t : Twig V K} {s : Store V K} {u : ℤ}

namespace SameBank

theorem stored (a : SameBank C Y Z) (s : Stored P Y C h q M t) : Stored P Z C h q M t := by
  induction s with
  | point b p => exact .point ⟨a.free.mpr b.openAt,b.zero,b.alt,b.coord⟩ p
  | pair b p => exact .pair ⟨a.free.mpr b.openAt,b.zero,b.alt,b.coord⟩ p
  | fork b _ ih => exact .fork b fun i p => ih i p (a.sub fun _ r => r.1)
  | @held P P₀ Y C h q M l f d A N b c v w _ =>
    have z : Sealed P P₀ Z C h q M l f d A N :=
      ⟨v.toStem,v.old,v.held,v.room,a.pinned.mpr v.owner,(a.read v.center).trans v.entry⟩
    apply Stored.held z
    rw [a.under v.center]
    exact w

omit [Field K] [DecidableEq V] in
theorem guard (a : SameBank C Y Z) (s : Guard Y C h t u) : Guard Z C h t u := by
  classical
  induction t generalizing h C u with
  | point | pair => trivial
  | fork l f b c ih =>
    rw [Guard] at s ⊢
    have d : Pinned Z C h ↔ Pinned Y C h := a.pinned
    simp only [d]
    split at s <;> rename_i p
    · rw [if_pos p]; exact s
    rw [if_neg p]
    exact fun i p => ih _ (a.sub fun _ r => r.1) (s i p)

theorem cache (a : SameBank C Y Z) (t : Cache P Y C s M) : Cache P Z C s M :=
  ⟨t.toSheet,fun i p => (a.sub (D := region C s.m (s.m i)) fun _ r => r.1).stored
    (t.stored i p)⟩

omit [Field K] [DecidableEq V] in
theorem clear (a : SameBank C Y Z) (t : Clear Y C s u) : Clear Z C s u :=
  fun i p => (a.sub (D := region C s.m (s.m i)) fun _ r => r.1).guard (t i p)

end SameBank

end
end FastLDMI.Tier.Batch
