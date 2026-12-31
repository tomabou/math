import Rank2.OnlineFrame.Ranges
import Rank2.UniformForest.Stack
import Rank2.Online.Base

/-! Compile a sorted enumeration into two dense maps. The reverse map is
initialized only for nonempty frame blocks when the ambient span is
affordable. -/
set_option autoImplicit false
namespace Rank2.OnlineFrame
open Online Address UniformForest
variable {I : Type} [Address I]

def idx (i : I) : Fin (span I) := ⟨key i, Address.lt _⟩

def record (table : Vector ℕ (span I)) (off : ℕ) : List I → Run (Vector ℕ (span I))
  | [] => .step table 8
  | i::l =>
    let t := record (table.set (idx i) off) (off+1) l
    ⟨t.val,t.work+32,t.peak⟩

theorem record_ok (t : Vector ℕ (span I)) (o : ℕ) (l : List I) :
    (record t o l).work = 32*l.length+8 ∧ (record t o l).peak = 0 := by
  induction l generalizing t o with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [record,List.length_cons,Nat.mul_succ]
    obtain ⟨h,h'⟩ := ih (t.set (idx i) o) (o+1)
    exact ⟨by omega,h'⟩

theorem record_other (t : Vector ℕ (span I)) (o : ℕ) (l : List I) (i : I) (h : i ∉ l) :
    (record t o l).val.get (idx i) = t.get (idx i) := by
  induction l generalizing t o with
  | nil => rfl
  | cons j l ih =>
    have he : key j ≠ key i := fun e => h (List.mem_cons.mpr (.inl (inj e).symm))
    have hi : i ∉ l := fun hl => h (List.mem_cons_of_mem _ hl)
    rw [record]
    refine (ih _ _ hi).trans ?_
    exact Vector.getElem_set_ne (Address.lt j) (Address.lt i) he

theorem record_at (t : Vector ℕ (span I)) (o : ℕ) (l : List I) (hl : l.Nodup)
    (k : ℕ) (hk : k < l.length) :
    (record t o l).val.get (idx l[k]) = o+k := by
  induction l generalizing t o k with
  | nil => cases hk
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    cases k with
    | zero =>
      rw [List.getElem_cons_zero,record]
      refine (record_other _ _ _ i hi).trans ?_
      exact Vector.getElem_set_self (Address.lt i)
    | succ k =>
      rw [List.getElem_cons_succ,record]
      exact (ih _ _ hn k (by simpa using hk)).trans (by omega)
end Rank2.OnlineFrame
