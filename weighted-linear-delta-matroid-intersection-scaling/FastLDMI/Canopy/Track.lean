import FastLDMI.Canopy.Deposit
import FastLDMI.Pulse.History
import FastLDMI.Pulse.Search

/-! # Metered tables of components and representatives -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]

def writeGroups (v : Axis V) (s : Fin k → Event V K) (a : Fin k) (b : V → V) := do
  let e ← read s a
  let c ← ref e.scope
  let i ← ref e.hub
  tab v fun j => do
    let u ← bit c j
    test u (fun _ => ref i) (fun _ => read b j)

def allGroups (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) := do
  let b ← ref Y.m
  history b (writeGroups v s)

theorem allGroups_val [Fintype V] (v : Axis V) {s : Fin k → Event V K}
    {P : Input V K} {D : Finset V} (w : Unroll.Path P D s) :
    (allGroups v s (w.x 0)).val = groups w := by
  rw [allGroups,bind_val,ref_val]
  refine history_val _ _ rfl ?_
  intro i
  funext j
  simp only [writeGroups,bind_val,Pulse.read,ref_val,tab_val,bit,test_val,decide_eq_true_eq]
  exact ((w.step i).merged j).symm

theorem allGroups_le (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) :
    (allGroups v s Y).time ≤ 16+k*(40+v.len*13) := by
  have e (a : Fin k) (b : V → V) : (writeGroups v s a b).time ≤ 12+v.len*13 := by
    have u (j : V) : (do
        let z ← bit (s a).scope j
        test z (fun _ => ref (s a).hub) (fun _ => read b j)).time ≤ 9 := by
      simp only [bind_time,bit,test_time,ref_time,Pulse.read]; split <;> decide
    simp only [writeGroups,bind_time,Pulse.read,ref_time,ref_val]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (tab_le v u) _) _) _
      |>.trans (by omega)
  have r := history_le Y.m _ e
  simp only [allGroups,bind_time,ref_time,ref_val]
  rw [show (12+v.len*13+28) = 40+v.len*13 by omega] at r
  omega

def writePtr (v : Axis (Axes T I)) (u : Axis (I ⊕ I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) (a : Fin k) (b : I ⊕ I → Axes W I) := do
  let e ← read s a
  let i ← ref e.hub
  let keys ← ref d.key
  let h ← read keys a
  tab u fun j => do
    let x ← ref (inr j : Axes T I)
    let l ← equal v x i
    test l (fun _ => ref (inl h)) (fun _ => read b j)

def allPtrs (v : Axis (Axes T I)) (u : Axis (I ⊕ I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) := do
  let y ← tab u fun i => ref (inr i : Axes W I)
  history y (writePtr v u d s)

theorem allPtrs_val (v : Axis (Axes T I)) (u : Axis (I ⊕ I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) :
    (allPtrs v u d s).val = fun n => ptr d s n.val := by
  apply history_val _ _ (by funext i; rfl)
  intro a
  funext j
  simp only [writePtr,bind_val,Pulse.read,ref_val,tab_val,Pulse.equal,test_val,
    decide_eq_true_eq,Fin.val_succ,Fin.val_castSucc,ptr_succ]

theorem allPtrs_le (v : Axis (Axes T I)) (u : Axis (I ⊕ I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) :
    (allPtrs v u d s).time ≤ 19+u.len*5+k*(44+u.len*15) := by
  have e (a : Fin k) (b : I ⊕ I → Axes W I) :
      (writePtr v u d s a b).time ≤ 16+u.len*15 := by
    have z (j : I ⊕ I) : (do
        let x ← ref (inr j : Axes T I)
        let l ← equal v x (s a).hub
        test l (fun _ => ref (inl (d.key a))) (fun _ => read b j)).time ≤ 11 := by
      simp only [bind_time,equal,test_time,ref_time,Pulse.read]; split <;> decide
    simp only [writePtr,bind_time,Pulse.read,ref_time,ref_val]
    have t := tab_le u z
    simp only [Pulse.read] at t
    omega
  have l := tab_le u (p:=fun i => ref (inr i : Axes W I)) (n:=1) (fun _ => le_rfl)
  have r := history_le (@inr W (I ⊕ I)) _ e
  rw [allPtrs,bind_time,tab_val]
  simp only [ref_val]
  rw [show (16+u.len*15+28) = 44+u.len*15 by omega] at r
  exact (Nat.add_le_add (Nat.add_le_add_right l 1) r).trans (by omega)

end FastLDMI.Harvest.Code
