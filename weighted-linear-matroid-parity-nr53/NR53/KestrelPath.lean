import NR53.HarrierPost
import NR53.SilentPriorMask
import NR53.BundleLapPath

/-! The only possible explicit entry at a normal rank is the initial activation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Reserve Reserve.Splice OrderTree
variable {F : Type} [Field F] [DecidableEq F] {p p' p'' : Tablet F}
  {a : Front.Data F} {q : Reserve.Index} {j t k i l r : ℕ}
open Reserve.Bundle
variable {h : Splice.Settings F} {f f' : LineUp F} {b : Bundle.Directory}

theorem seed_notes (a : Front.Data F) (c : Reserve.Config F) (p : Tablet F) (i : ℕ) :
    Notes p (seedDesk a c p i) 1 := by
  have d : Notes p (activateAt a c p i) 1 := by
    unfold activateAt
    dsimp only
    split
    · exact wake_notes ..
    exact Notes.step rfl
  exact ⟨d.valid,d.length⟩

theorem refill_notes (a : Front.Data F) (p : Tablet F) (z : Reserve.Queue F)
    (k : ℕ) (l : Inbox) : Notes p (refill a p z k l) 1 := by
  unfold refill
  split
  · exact wake_notes ..
  exact Notes.step rfl

/-! Every successful post and all its contractions fit in the already charged branch length. -/
theorem hop_notes (d : Hop a h f f' t j) : Notes f.1.1 f'.1.1 t := by
  cases d with
  | ring => exact (refill_notes ..).mono (Nat.succ_pos _)
  | drop => exact Notes.step rfl
  | @accept v ds m _ _ b =>
    obtain ⟨_,u,_,z,_,rfl,_⟩ := b
    have l : m+1 ≤ acceptFee a h f m := by
      unfold acceptFee Reserve.feeAt
      have e := Nat.le_mul_of_pos_right
        (Reserve.degree (marksAt h f).1 (keyOf f+1)+m+2) (show 0 < h.1.2.2.2.2+1 by omega)
      omega
    exact (z.notes.trans (post_notes a u _ _ _ _)).mono l

/-! Compose the per-branch write bounds through the physical route. Preview values are never counted as part of the final table. -/
theorem step_notes (d : Bundle.Step a b h f f' t j) : Notes f.1.1 f'.1.1 t := by
  obtain ⟨_,_,_,_,_,u,rfl,_,g,_⟩ := d
  exact (hop_notes u).mono g

theorem route_notes (d : Bundle.Route a b h p f f' l t j) : Notes f.1.1 f'.1.1 t := by
  induction d with
  | stop => exact Notes.refl _
  | take g _ ih => exact (step_notes g).trans ih

theorem prior_notes {v : Pause F} {m : Manual F}
    (d : Bundle.Route a b h p (unmarked a m.1.2.1 v i) f' l t j) :
    Notes v.1.1 (oldOutput a m v i f').1.1 (t+1) := by
  have r := (seed_notes a m.1.2.1 v.1.1 i).trans (route_notes d)
  rw [Nat.add_comm] at r
  exact ⟨r.valid,r.length⟩

end NR53.Front.Look
