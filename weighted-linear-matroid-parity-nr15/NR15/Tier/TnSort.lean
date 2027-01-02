import NR15.Flag.MergeRun
import NR53.ArchiveCost
import NR53.ScanIds
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk.Clock
open NR53 Front Front.Archive Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m : ℕ}
  {v : Mem ℕ} {a : Ids} {q : Mem ℤ} {H : ℕ → Prop}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 600000

def insert (a : Ids) (t : ℕ) :=
  if 0 < a.1 ∧ a.2 (a.1-1) = t then a else pushId t a

def collect (v : Mem ℕ) :=
  scan ((0,fun _ => 0) : Ids) (fun i a => insert a (v i))

structure Ascending (v : Mem ℕ) (m : ℕ) (a : Ids) : Prop where
  bound : a.1 ≤ m
  valid : ∀ i < a.1, ∃ j < m, a.2 i = v j
  cover : ∀ j < m, ∃ i < a.1, a.2 i = v j
  strict : ∀ i j, i < j → j < a.1 → a.2 i < a.2 j

theorem Ascending.add (w : Ascending v m a) (u : ∀ i < m, v i ≤ v m) :
    Ascending v (m+1) (insert a (v m)) := by
  rw [insert]
  split
  next g =>
    refine ⟨w.bound.trans (Nat.le_succ _),?_,?_,w.strict⟩
    · intro i h
      obtain ⟨j,t,e⟩ := w.valid i h
      exact ⟨j,Nat.lt_succ_of_lt t,e⟩
    intro j h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · exact w.cover j h
    exact ⟨_,Nat.sub_lt g.1 Nat.one_pos,g.2⟩
  next g =>
    refine ⟨Nat.succ_le_succ w.bound,?_,?_,?_⟩
    · intro i h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with l|rfl
      · obtain ⟨j,t,e⟩ := w.valid i l
        exact ⟨j,Nat.lt_succ_of_lt t,(ite_eq_right l.ne).trans e⟩
      exact ⟨m,Nat.lt_succ_self _,store_same ..⟩
    · intro j h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with l|rfl
      · obtain ⟨i,t,e⟩ := w.cover j l
        exact ⟨i,Nat.lt_succ_of_lt t,(ite_eq_right t.ne).trans e⟩
      exact ⟨a.1,Nat.lt_succ_self _,store_same ..⟩
    intro i j h t
    have l : i < a.1 := h.trans_le (Nat.le_of_lt_succ t)
    change store _ _ _ _ < store _ _ _ _
    rw [store,ite_eq_right l.ne]
    rcases Nat.lt_succ_iff_lt_or_eq.mp t with r|rfl
    · rw [store,ite_eq_right r.ne]
      exact w.strict _ _ h r
    rw [store_same]
    obtain ⟨k,t,e⟩ := w.valid _ (show a.1-1 < a.1 by omega)
    have z : a.2 (a.1-1) < v m := lt_of_le_of_ne (e.trans_le (u k t))
      (fun y => g ⟨by omega,y⟩)
    rcases (show i ≤ a.1-1 by omega).eq_or_lt with e'|e'
    · rwa [e']
    exact (w.strict _ _ e' (by omega)).trans z

theorem ascending (h : ∀ i j, i ≤ j → j < m → v i ≤ v j) :
    Ascending v m (collect v m) := by
  induction m with
  | zero => exact ⟨le_rfl,by simp [collect,scan],by simp,by simp [collect,scan]⟩
  | succ m w =>
    exact (w fun _ _ t u => h _ _ t (Nat.lt_succ_of_lt u)).add
      (fun _ u => h _ _ u.le (Nat.lt_succ_self _))

end NR15.Chamber.Desk.Clock

