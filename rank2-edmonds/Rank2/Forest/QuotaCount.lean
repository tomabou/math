import Rank2.Forest.Quota
import Rank2.Forest.GroupTallies

/-! The retention cap for each tree comes from the measured sizes.
The index returned by the scatter is used directly as the counter of
the prefix scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Archive

variable {m p : ℕ} {O : Memory m p} {A : Wire} {K : Type} [Field K] [DecidableEq K]

def fromSize (l : Positions O) (i : O.nodes) :
    Select (Both A (GroupWrite.Directory O.nodes)) (Finset O.nodes) :=
  .keep (.atIdx .snd i)
    ((CapList.walk (available l i) (serial (priority O))).bind fun s => .label s.1.toFinset)

def retainCounted (l : Positions O) : Select A (Routes O) :=
  .keep (GroupWrite.sizes O)
    ((Flow.collect (fromSize l)).bind fun r => .send r .fst)

theorem from_size (g : Gauge K) (x : A K) (l : Positions O) (i : O.nodes) :
    Selects g (fromSize (A:=A) l i) (x,GroupWrite.size O) (fun t => t = quota l i)
      (8*Fintype.card O.nodes+5) 0 := by
  have h := CapList.walked (A:=Both A (GroupWrite.Directory O.nodes)) g (x,GroupWrite.size O) (available l i) (serial (priority O))
    (GroupWrite.size O i)
  rw [serial_length] at h
  have ht : Meets ((Code.atIdx (Code.snd (A:=A) (B:=GroupWrite.Directory O.nodes)) i).run
      (height g) (x,GroupWrite.size O)) (GroupWrite.size O i) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine (Arrives.keep ht (Arrives.bind (v:=0) (b:=0) h ?_)).weaken (by omega) le_rfl
  rintro _ _ ⟨rfl,rfl⟩
  exact Arrives.label ⟨rfl,rfl⟩

theorem retained_counted (g : Gauge K) (x : A K) (l : Positions O) :
    Selects g (retainCounted l) x (fun t => t = quota l) (m*(8*m+16)) 0 := by
  have h := Selects.collect (U:=fun i t => t = quota l i)
    (v:=fun _ => 8*Fintype.card O.nodes+5) (from_size g x l)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  refine (Arrives.keep (GroupWrite.sizes_ok g x O)
    (Arrives.bind (v:=0) (b:=0) h ?_)).weaken ?_ le_rfl
  · rintro _ _ ⟨ht,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨funext ht,rfl⟩
  have hh : Fintype.card O.nodes ≤ m := O.cover.bound.trans (Charge.count_le _)
  have ht := Nat.mul_le_mul hh (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hh) 5)
  exact (Nat.add_le_add_left (Nat.add_le_add_right ht 0) (11*m)).trans (by ring_nf;omega)

end Archive
end Rank2.Forest
