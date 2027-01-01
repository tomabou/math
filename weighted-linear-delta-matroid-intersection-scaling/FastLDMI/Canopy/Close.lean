import FastLDMI.Canopy.Read

/-! # Identification of stored entries at their first meeting -/
open Matrix
open scoped Matrix
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {V K : Type} [DecidableEq V] {k : ℕ}
  {i j x y : V} {a : Fin k} {t : ℕ}
  {P : Input V K} {U : Finset V} {s : Fin k → Event V K}
open Polar
noncomputable section
variable [Fintype V] [Field K] {w : Unroll.Path P U s} {B : Matrix V V K}

structure Closed (w : Unroll.Path P U s) (B : Matrix V V K) : Prop where
  alt : Alt P.mat
  contact : B = exterior (w.x k).m (w.L k) P.mat
  price : ∀ i j, B i j ≠ 0 → -(w.x k).q i ≤ (w.x k).q j

theorem closed {X : Store V K} (p : Alt P.mat) (u : Forest P All X (w.L k))
    (e : w.x k = stripe X) : Closed w X.B := by
  refine ⟨p,?_,?_⟩
  · rw [e]; exact u.whole.2.2
  rw [e]; exact fun _ _ => u.price _ _ trivial trivial

namespace Closed
variable (v : Closed w B) {W : Type} [DecidableEq W]
include v

theorem saved {n : Fin (k+1)} (z : atTime w i j = n) (b : P.mate i ≠ i) :
    gate s (w.x 0) B n i j = transformed w n i j ∧
      (transformed w n i j ≠ 0 → -(w.x n.val).q i ≤ (w.x n.val).q j) := by
  by_cases h : (w.x 0).m i = (w.x 0).m j
  · subst n
    have f := ground_read w v.alt h b B
    rw [atTime_first w h] at f ⊢
    exact f
  rw [gate,if_neg h]
  have u := atTime_different w h z
  cases n using Fin.lastCases
  · rw [dif_neg (by simp)]
    simp only [Fin.val_last] at u
    have e : B i j = transformed w k i j := by
      rw [v.contact,exterior,of_apply,if_neg u]
      rfl
    exact ⟨e,fun d => v.price i j (fun g => d (e.symm.trans g))⟩
  next a =>
    rw [Fin.val_castSucc,dif_pos a.isLt]
    obtain ⟨l,r⟩ := inside w z h
    obtain ⟨e,g⟩ := low_read (w.step a) ((w.valid a).unit v.alt) l r u
    exact ⟨e,fun d => g (fun m => d (e.symm.trans m))⟩

omit v in
theorem common (d : Slot W k) {n : Fin (k+1)} (z : atTime w i j = n) (u : n.val ≠ k) :
    loc d w n.val i = loc d w n.val j := by
  by_cases h : (w.x 0).m i = (w.x 0).m j
  · subst n
    rw [atTime_first w h]
    exact loc_eq d w h (Nat.zero_le _)
  cases n using Fin.lastCases
  · exact (u rfl).elim
  next a =>
    obtain ⟨l,r⟩ := inside w z h
    exact (loc_child d w l).trans (loc_child d w r).symm

end Closed
end
end FastLDMI.Harvest
