import FastLDMI.Audit.CellOrigin.History

/-!
# Replay with one immutable contact table

All derived nodes refer to the same table X. The final root matrix is
materialized separately and does not add an extra masking layer.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Replay Replay.Code

theorem save_equal (d : Axis V) (X : Matrix V V K) (y : Stripe V K)
    (s : Event V K) (a : Action V K) :
    (record d s a y X).val = ((Instruction.replay s a).children d X y).val ∧
    (record d s a y X).time = ((Instruction.replay s a).children d X y).time + 27 := by
  have w : (save y X).time = 16 := rfl
  simp only [record,Instruction.children,Instruction.parent,Instruction.hub,Instruction.row,
    Instruction.length,held_eq,trees,bind_val,bind_time,ref_time,ref_val,w]
  exact ⟨trivial,by omega⟩

theorem perform_replay (d : Axis V) (X : Matrix V V K) (y : Stripe V K)
    (s : Fin k → Event V K) (a : Fin k → Action V K) (i : Fin k) :
    let p := Instruction.replay (s i) (a i)
    (perform d s a X i y).val = p.apply d X y ∧
    (perform d s a X i y).time + 9 = p.ticks d X y := by
  obtain ⟨v,w⟩ := save_equal d X y (s i) (a i)
  simp only [perform,write,Instruction.apply,Instruction.ticks,Instruction.marks,
    Instruction.control,Instruction.fees,bind_time,bind_val,Pulse.read,ref_time,ref_val,v,w]
  exact ⟨trivial,by omega⟩

private theorem advance (y : A) (f : Fin k → A → Pulse A) (n : ℕ) (h : n+1 ≤ k) :
    let r := steps y f n (Nat.le_of_succ_le h)
    let p := f ⟨n,h⟩ r.val
    (steps y f (n+1) h).val = p.val ∧
    (steps y f (n+1) h).time = r.time + (p.time + 9) := by
  rw [steps]
  simp only [bind_val,bind_time,ref_time,ref_val,plus]
  exact ⟨trivial,by omega⟩

theorem replay_prefix (d : Axis V) (X : Matrix V V K) (y : Stripe V K)
    (s : Fin k → Event V K) (a : Fin k → Action V K) (n : ℕ) (h : n ≤ k) :
    let r := steps y (perform d s a X) n h
    ∃ t, History d X y n r.val t ∧ r.time = 3 + t := by
  induction n with
  | zero => exact ⟨0,.seed,rfl⟩
  | succ n ih =>
    let z := steps y (perform d s a X) n (Nat.le_of_succ_le h)
    let i : Fin k := ⟨n,h⟩
    obtain ⟨t,g,b⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨j,l⟩ := advance y (perform d s a X) n h
    obtain ⟨v,w⟩ := perform_replay d X z.val s a i
    dsimp only
    rw [j,l,v,w,b,Nat.add_assoc]
    exact ⟨_,g.append (.replay (s i) (a i)),rfl⟩

def base (X : Matrix V V K) (y : Stripe V K) : Store V K :=
  ⟨held X y,y.nodes⟩

def stripe (s : Store V K) : Stripe V K := ⟨s.m,s.q,s.nodes⟩

theorem root_render (d : Axis V) (X : Matrix V V K) (y : Stripe V K) :
    let M := Pulse.fill d d (load d y.m X)
    Dense d M ∧ (render d y X).val = base X y ∧
      (render d y X).val.B = M.val ∧ (render d y X).time = M.time + 8 := by
  refine ⟨fill_dense _ _,?_,rfl,?_⟩
  · rw [render_val,base,held_eq]; rfl
  · simp only [render,Pulse.fill,bind_time,ref_time,ref_val]; omega

/-- This holds for every number of events including zero. The history
contains the ordered updates together with their actual clocks. -/
theorem run_exact (d : Axis V) (X : Matrix V V K) (y : Stripe V K)
    (s : Fin k → Event V K) (a : Fin k → Action V K) :
    let r := Replay.Code.run d s a y X
    ∃ (z : Stripe V K) (t : ℕ) (M : Pulse (Matrix V V K)),
      History d X y k z t ∧ Dense d M ∧
      r.val = base X z ∧ r.val.B = M.val ∧ r.time = 3+t+1+(M.time+8) := by
  let z := steps y (perform d s a X) k le_rfl
  obtain ⟨t,h,c⟩ := replay_prefix d X y s a k le_rfl
  obtain ⟨m,r,g,b⟩ := root_render d X z.val
  refine ⟨z.val,t,_,h,m,r,g,?_⟩
  simp only [Replay.Code.run,bind_time,c]
  rw [b]

end
end FastLDMI.Audit.CellOrigin
