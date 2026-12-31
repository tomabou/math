import NR53.DuoStack

/-! A scalar decision procedure for the seven required masks. A distinct center and all seven equal domains are tested. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
namespace Duo
variable {j r : ℕ} {L : Set (Fin n)} {i₀ j₀ : Fin n}

def both (i j : ℕ) := store (store (fun _ => false) i true) j true

def alike (n : ℕ) (x y : Item F) := masks (area x) (area y) n

def group (n : ℕ) (x : Item F) : ℕ → Replace.Packet F → Bool
  | 0,_ => true
  | k+1,t => if alike n x (head t) then group n x k (cut t 1) else false

def check (n : ℕ) (x : Item F) (t : Replace.Packet F) :=
  if decide (5 < t.1) then
    if decide (x.1.1 = (head t).1.1) then false else
    if masks (area x) (both x.1.1 (head t).1.1) n then group n x 6 t else false
  else false

theorem alike_eq (h : Note n x a) (g : Note n y b) :
    alike n x y ↔ b.domain = a.domain := by
  rw [alike,masks_ok,Set.ext_iff]
  apply forall_congr'
  intro i
  rw [← h.area,← g.area,eq_comm]
  simp [area]

theorem group_eq (h : Note n x a) (m : Stack n t xs) (l : k ≤ xs.length) :
    group n x k t ↔ SingleZone a.domain (xs.take k) := by
  induction k generalizing t xs with
  | zero => simp [group,SingleZone]
  | succ k ih =>
    cases xs with
    | nil => simp at l
    | cons b xs =>
      obtain ⟨g,v⟩ := remove m
      rw [group,List.take_succ_cons]
      by_cases y : b.domain = a.domain
      · rw [ite_eq_left ((alike_eq h g).mpr y),ih v (Nat.le_of_succ_le_succ l)]
        simp [SingleZone,y]
      rw [ite_eq_right (mt (alike_eq h g).mp y)]
      simp [SingleZone,y]

theorem two_eq (h : Note n x a) (g : Note n y b) :
    masks (area x) (both x.1.1 y.1.1) n ↔ a.domain = {a.center,b.center} := by
  rw [masks_ok,Set.ext_iff,h.pin,g.pin]
  apply forall_congr'
  intro i
  rw [← h.area]
  by_cases d : i = a.center
  · simp [both,area,store,Fin.val_inj,d]
  by_cases e : i = b.center
  · simp [both,area,store,e]
  simp [both,area,store,Fin.val_inj,d,e]

theorem check_eq (h : Note n x a) (m : Stack n t (b::ys)) :
    check n x t ↔ Fits a b ys := by
  have g := (remove m).1
  by_cases l : 5 ≤ ys.length
  · have u : 5 < t.1 := by rw [m.1]; exact Nat.succ_lt_succ l
    have w : 6 ≤ (b::ys).length := Nat.succ_le_succ l
    have r : group n x 6 t ↔ b.domain = a.domain ∧ SingleZone a.domain (ys.take 5) := by
      rw [group_eq h m w,List.take_succ_cons]
      simp [SingleZone]
    rw [check,ite_eq_left (decide_eq_true u)]
    have z := two_eq h g
    rw [h.pin,g.pin] at z
    simp [z,r,Fits,l,h.pin,g.pin,Fin.val_inj]
  · have u : ¬5 < t.1 := by rw [m.1,List.length_cons];omega
    simp [check,u,Fits,l]
end Duo
end NR53.Branched.Reduce
