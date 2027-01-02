import NR53.MassScore
import NR53.FlexInvoice

/-! Read off the direction, mode, transfer type, pivot and complete mask of every nontrivial instruction in the generated transfer segments. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

def detached (n m : ℕ) (p u : Mem ℕ) (o : Bool) (w : ℕ) :=
  (range n).filter (fun i => Detach n m p u o i ∧ (i < w ∨ otherAt (tables n m p u) i < w))
def shifted (n w : ℕ) (p u : Mem ℕ) :=
  (range w).filter (fun i => ¬Large n p i ∧ Large n u i)
def sends (n m : ℕ) (p u : Mem ℕ) (o : Bool) :=
  (range n).filter (fun i => Bulk n m p u o i)

theorem send_iff : i ∈ sends n m p u o ↔ i < n ∧ Bulk n m p u o i := by simp [sends]

theorem emitted (a : Crossing n m p u) (l : i < n) :
    let q := series F t b o n m p u i
    time q = t ∧ dir q = b ∧
      (tag q = 4 ∨ (tag q = 1 ∧ i ∈ detached n m p u o (span m n b)) ∨
        (tag q = 0 ∧ i ∈ sends n m p u o ∧ i < span m n b ∧ family q = o ∧
         first q = i ∧ marks q = mask (span m n b) (basisOf p u o) i)) := by
  dsimp only
  by_cases h : Bulk n m p u o i
  · rw [choose_bulk a.refines a.size h]
    obtain ⟨x,y,z⟩ := part_info (F:=F) (t:=t) (b:=b) (o:=o)
      (w:=span m n b) (p:=basisOf p u o) (r:=i) rfl
    refine ⟨x,y,Or.imp_right (fun g => Or.inr ?_) z⟩
    exact ⟨g.1,send_iff.mpr ⟨l,h⟩,g.2.2.2.2,g.2.1,g.2.2.1,g.2.2.2.1⟩
  by_cases h' : Detach n m p u o i
  · rw [choose_pair a.refines a.size a.coarse l h']
    obtain ⟨x,y,z⟩ := free_info (F:=F) (t:=t) (b:=b) (w:=span m n b)
      (i:=i) (j:=otherAt (tables n m p u) i)
    refine ⟨x,y,Or.imp_right (fun g => Or.inl ⟨g.1,?_⟩) z⟩
    exact mem_filter.mpr ⟨mem_range.mpr l,h',g.2⟩
  rw [series,action,ite_eq_right (mt (check_send a.refines a.size).mp h),
    ite_eq_right (mt (check_free a.refines a.size a.coarse l).mp h')]
  exact ⟨rfl,rfl,Or.inl rfl⟩

theorem bulk_limit (a : Crossing n m p u) :
    bulks (series F t b o n m p u) n ≤ (sends n m p u o).card := by
  rw [bulks,hits_eq]
  apply card_le_card
  intro i h
  obtain ⟨d,e⟩ := mem_filter.mp h
  rcases (emitted (F:=F) (t:=t) (b:=b) (o:=o) a (mem_range.mp d)).2.2 with g|g|g
  · exact (by omega : False).elim
  · exact (by have := g.1;omega : False).elim
  exact g.2.1

end NR53.Held.Online.Flex.Mass
