import NR53.SweepWord
import NR53.SweepTape

/-! Effect of a scalar instruction on mathematical entries and on the two arrays of held directions. A zero step leaves both unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Sweep
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k p i j h r s t w c l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}

theorem step_value :
    atDir (explicit B (instr t b k (r,v))) b i j =
      if i = k then atDir B b k j + v * atDir B b r j else atDir B b i j := by
  by_cases e : v = 0
  · cases b <;> by_cases l : i = k <;> simp [instr,e,idleAt,plain,word,explicit,tag,atDir,axis,l]
  cases b <;> simp [instr,e,plain,word,explicit,tag,dir,first,second,scalar,atDir,axis,sheared]

theorem step_frame :
    update z (instr t b k (r,v)) = if v = 0 then z else shear z b k r v := by
  by_cases e : v = 0 <;> simp [instr,e,idleAt,plain,word,update,tag,dir,first,second,scalar]

/-! Sweep one side independently. Earlier changes cannot change a source of a later addition. Legality reduces to the initial held directions. -/
def linePass (t : ℕ) (b : Bool) (d : Offset F) : Tape F := fun i => instr t b i (d i)

theorem pass_value (a : FixedSources n d) (u : k ≤ n) :
    atDir (values (linePass t b d) B k) b i j =
      if i < k then atDir B b i j + (d i).2 * atDir B b (d i).1 j else atDir B b i j := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have h := fun i => @ih i (by omega)
    have v : atDir (values (linePass t b d) B k) b (d k).1 j = atDir B b (d k).1 j := by
      rw [h]
      simp [a.pivot k u]
    rw [values_step,show linePass t b d k = instr t b k ((d k).1,(d k).2) by rfl,step_value,v]
    by_cases l : i = k
    · subst i;rw [ite_eq_left rfl,h,ite_eq_right (lt_irrefl _),ite_eq_left (Nat.lt_succ_self _)]
    rw [ite_eq_right l,h]
    have e : i < k+1 ↔ i < k := by omega
    rw [if_congr e rfl rfl]

/-! Full row pass followed by a full column pass. The second pass reads rows after modification, so the cross term is retained. Aligned opening instructions remain legal. -/
def both (t m : ℕ) (d : Offset F) : Tape F :=
  stitch (linePass t true d) m (linePass t false d)

theorem both_value (a : FixedSources m d) (g : FixedSources n d) (u : i < m) (v : j < n) :
    values (both t m d) B (m+n) i j = after B d d i j := by
  rw [both,second_values]
  let A := values (linePass t true d) B m
  change atDir (values (linePass t false d) A n) false j i = _
  rw [pass_value g le_rfl,ite_eq_left v]
  change atDir A true i j + (d j).2 * atDir A true i (d j).1 = _
  unfold A
  rw [pass_value a le_rfl,pass_value a le_rfl,ite_eq_left u,ite_eq_left u,after_at]
  simp only [atDir,axis,ite_true]
  ring

def Aligned (n : ℕ) (d e : Offset F) :=
  ∀ i < n, (e i).2 ≠ 0 → ((d i).2 ≠ 0 → (d i).1 = (e i).1) ∧ (d (e i).1).2 = 0

/-! Code for each instruction of a pair of passes and for a dense list of the instructions. The index, dimensions and the scalar accessors are all computed by the program. -/
section

def densify (k : ℕ) (Q : Tape F) := tab (idleAt F 0 true) k Q

variable {Q : Tape F}

theorem copy_frames (l : i ≤ k) : frames (densify k Q) z i = frames Q z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : densify k Q i = Q i := tab_in _ _ l
    rw [frames_step,frames_step,h,ih (by omega)]

theorem copy_values (l : i ≤ k) : values (densify k Q) B i = values Q B i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : densify k Q i = Q i := tab_in _ _ l
    rw [values_step,values_step,h,ih (by omega)]

end

end NR53.Held.Online.Sweep
