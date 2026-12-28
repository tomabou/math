import GMP.Near.Prefix.Layer
import GMP.Near.Fixed.Collect

/-!
# Initializing list descriptors and paying the cursor credit
-/

namespace GMP.Near.Prefix

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

def item (z : (Directory × ℕ) × ℕ) := start (span z.1.1 z.2)

def itemFormula : Formula Bit item :=
  Formula.save
    (Formula.lift (.read (.pair .index .index) (.fst (.fst .arg)) (.snd .arg)
      (.lit (.pair .index .index) (0,0))))
    (Formula.pure (scalar Bit)
      (.pair (.fst (.snd .arg)) (.snd .arg)))

def install (d : Directory) : Run Table :=
  Cost.bind (size d) fun n => collect (0,0,0) itemFormula n (d,n)

theorem checkedInstall : Checked Bit (fun d => keep d (install d)) := by
  apply letKeep (.size .arg)
  exact .output (checkedCollect (0,0,0) itemFormula (.snd .arg)) (.split .fst .arg)

theorem installed (d : Directory) :
    (install d).1.size = d.size ∧
    (∀ j < d.size, cursor (install d).1 j = start (span d j)) ∧
    (install d).2 ≤ 5+9*d.size := by
  obtain ⟨len,eq,tm⟩ := collect_spec (0,0,0) itemFormula (d,d.size) d.size 2
    (fun _ _ => le_rfl)
  simp only [install,Cost.bind,size]
  refine ⟨len,?_,by omega⟩
  intro j lt
  rw [cursor,eq j lt]
  rfl

theorem initial_total (d : Directory) : total (install d).1 = 2*mass d := by
  obtain ⟨len,eq,_⟩ := installed d
  rw [total,len,mass,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [eq j (Finset.mem_range.mp hj),credit,start,two_mul]

variable {E : Type} {W : World E} {d : Directory}

theorem install_spec (s : Listed W d) (A : ℕ) :
    let z := install d
    Stored W d z.1 ∧ z.2+A*total z.1 ≤ 5+9*d.size+2*A*mass d := by
  obtain ⟨len,eq,tm⟩ := installed d
  refine ⟨⟨len,?_⟩,?_⟩
  · intro j lt
    rw [eq j lt]
    exact begin_saved W _ (s.valid j lt).1 (s.valid j lt).2
  rw [initial_total, Nat.mul_left_comm A 2,← Nat.mul_assoc]
  exact Nat.add_le_add_right tm _

end GMP.Near.Prefix
