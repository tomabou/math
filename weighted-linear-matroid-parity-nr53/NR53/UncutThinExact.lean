import NR53.UncutThin

/-! The paid forward and backward projections commute with a full logical change, including the saved length and coefficient information. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut
open Front Front.Look
variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
  {I : Type*} {T : I → ℝ} {z : Cabinet F} {a : MapData F} {u : Data F}
  {x : I → Cabinet F} {b : I → MapData F} {d : I → ℕ} {r : I → Packet F}
  {w : I → Mid F} {v : Held.Frame F} {s : Pocket F}

theorem thin_blocked (u : Data F) (h : ∀ i, factorAt (unplug a) i = factorAt a i) :
    blocked (thinData u) (unplug a) = blocked u a := by
  have e : badMark (thinData u) (unplug a) = badMark u a := by
    funext i
    rw [badMark,badMark,h]
    rfl
  rw [blocked,blocked,e]
  rfl

theorem thin_send (r : Packet F) (t : ℕ) (h : ∀ i, factorAt (unplug a) i = factorAt a i) :
    thinPacket (send (thinPacket r) (unplug a) t) = thinPacket (send r a t) := by
  have e : raySource (thinData r.1.1.1) (unplug a) = raySource r.1.1.1 a := by
    funext i
    rw [raySource,raySource,h]
    rfl
  simp only [thinPacket,send,along,nextData,thinData]
  rw [show raySource (r.1.1.1.1,r.1.1.1.2.1,(fun _ _ => 0),r.1.1.1.2.2.2) (unplug a) =
    raySource r.1.1.1 a from e]
  rfl

theorem forward_exact (z : Cabinet F) :
    forward (thin z) (unplug (contact z)) (elapsed z) = thinMid (climb z) := by
  have h (i : ℕ) : factorAt (unplug (contact z)) i = factorAt (contact z) i :=
    unplug_factor _ i (short_age _ i)
  refine Prod.ext (thin_send z.1 (elapsed z) h) ?_
  funext i
  change tab (false,blankPile F) z.1.1.1.1.1.1
    (fun j => install (blocked (thinData z.1.1.1.1) (unplug (contact z)))
      (thinData z.1.1.1.1) (unplug (contact z)) (elapsed z) j (thinPile (z.2 j))) i =
    thinMarked (tab (false,blankPile F) z.1.1.1.1.1.1
      (fun j => install (blocked z.1.1.1.1 (contact z)) z.1.1.1.1 (contact z) (elapsed z) j (z.2 j)) i)
  rw [thin_blocked _ h,tab,tab]
  split
  · exact thin_install _ _ _ _ _ (h i)
  · rfl

theorem backward_exact (w : Mid F) : backward (thinMid w) = thin (restoreAll w) := by
  refine Prod.ext rfl ?_
  funext i
  by_cases l : i < w.1.1.1.1.1.1
  · by_cases v : (w.2 i).1 = true <;>
      simp only [thin,backward,thinMid,restoreAll,tab,thinPacket,thinData,l,ite_true,popAt,thinMarked,v] <;> rfl
  · simp only [thin,backward,thinMid,restoreAll,tab,thinPacket,thinData,l,ite_false]
    rfl

theorem round_exact (z : Cabinet F) :
    backward (forward (thin z) (unplug (contact z)) (elapsed z)) = thin (hopBack z) := by
  rw [forward_exact,backward_exact]
  rfl
end NR53.Phys.Uncut
