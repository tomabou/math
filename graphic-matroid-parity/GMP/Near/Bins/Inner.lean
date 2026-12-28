import GMP.Near.Bins.Intervals

/-!
# The inner directory

Slot zero is empty. It is followed by all direct bins, then by
one singleton per registration. A singleton may be unused for
many states. Defining all of them at once avoids any insertion
into a list with a cached assertion.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

def file (z : Depot) := z.1.1
def binCount (z : Depot) := bins (file z)
def length (z : Depot) := entries (file z)
def totalBins (z : Depot) := binCount z + 1 + length z

def singleton (z : Depot) (i : ℕ) := binCount z + 1 + i

def endpoint (z : Depot) (i : ℕ) :=
  if i ≤ binCount z then load z.2.1 (i-1) else length z+(i-1-binCount z)

def atom (z : Depot) (j : ℕ) :=
  if j < length z then load z.2.2 j else j-length z

def totalFormula : Formula Bit totalBins := by fixed_formula
def endFormula : Formula Bit (fun z : Depot × ℕ => endpoint z.1 z.2) := by fixed_formula

def inner := table totalFormula (intervalFormula endFormula) (0,0)

theorem checkedInner : Checked Bit (fun z => keep z (inner z)) :=
  checkedTable totalFormula (intervalFormula endFormula) (0,0)

variable {z : Depot} {i j k : ℕ}

theorem Stock.start (h : Stock z) : endpoint z 0 = 0 := by
  rw [endpoint,ite_eq_left (Nat.zero_le _),Nat.zero_sub]
  exact h.grouped.index.zero

theorem Stock.end_bin (h : Stock z) (hi : i ≤ binCount z) :
    endpoint z (i+1) = load z.2.1 i := by
  rw [endpoint,Nat.add_sub_cancel]
  split
  · rfl
  next last =>
    have eq : i = binCount z := by omega
    rw [eq,Nat.sub_self,Nat.add_zero]
    exact h.grouped.index.top.symm

theorem end_single (z : Depot) (i : ℕ) :
    endpoint z (singleton z i) = length z+i := by
  rw [endpoint,ite_eq_right (show ¬ singleton z i ≤ binCount z by unfold singleton; omega),singleton]
  omega

theorem end_all (z : Depot) : endpoint z (totalBins z) = 2*length z := by
  change endpoint z (singleton z (length z)) = _
  rw [end_single,two_mul]

theorem Stock.mono (h : Stock z) (ij : i ≤ j) : endpoint z i ≤ endpoint z j := by
  unfold endpoint
  split
  next hi =>
    split
    · apply h.grouped.index.mono (Nat.sub_le_sub_right ij 1)
      change j-1 ≤ binCount z
      omega
    exact (h.grouped.index.bound ((Nat.sub_le i 1).trans hi)).trans (Nat.le_add_right _ _)
  split <;> omega

def Inner (z : Depot) (d : Prefix.Directory) :=
  Intervals (totalBins z) (endpoint z) d

theorem inner_spec : ∃ C, ∀ z, Stock z →
    Inner z (inner z).1 ∧ (inner z).2 ≤ C*(totalBins z+1) := by
  obtain ⟨C,h⟩ := table_spec totalFormula (intervalFormula endFormula) (0,0)
  refine ⟨C,?_⟩
  intro z hz
  obtain ⟨ok,tm⟩ := h z
  exact ⟨intervals_of_exact ok hz.start (fun _ _ le _ => hz.mono le),tm⟩

variable {d : Prefix.Directory}

theorem Inner.mass (h : Inner z d) : Prefix.mass d = 2*length z :=
  (Intervals.mass h).trans (end_all z)

theorem Inner.listed {E : Type} (h : Inner z d) (W : Prefix.World E)
    (count : W.count = 2*length z) : Prefix.Listed W d :=
  Intervals.listed h W ((end_all z).trans count.symm).le

theorem Inner.zero (h : Inner z d) (ok : Stock z) : Prefix.span d 0 = (0,0) := by
  rw [h.cell 0 (by unfold totalBins; omega),ok.start,ok.end_bin (Nat.zero_le _),
    ok.grouped.index.zero]

theorem Inner.bin (h : Inner z d) (ok : Stock z) (hk : k < binCount z) :
    Prefix.span d (k+1) = (load z.2.1 k,load z.2.1 (k+1)) := by
  rw [h.cell _ (by unfold totalBins; omega),ok.end_bin hk.le,ok.end_bin hk]

theorem Inner.single (h : Inner z d) (hi : i < length z) :
    Prefix.span d (singleton z i) = (length z+i,length z+i+1) := by
  rw [h.cell _ (by unfold totalBins singleton; omega),end_single]
  rw [show singleton z i+1 = singleton z (i+1) by unfold singleton; omega,end_single]
  rw [Nat.add_assoc]

end GMP.Near.Bins
