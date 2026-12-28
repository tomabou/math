import GMP.Near.Bins.Release

/-!
# Reading the registration array of a union graph

The owner is the vertex index and the row number is its original
row index. Repeated registrations are preserved. The input coordinate
array is indexed by the original row number, not by registration.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Feed := (Graph × Array Radix.Key) × ℕ × ℕ

def ranks (y : Feed) (j : ℕ) := y.1.2[j]?.getD (0,0,0,0)

def header (y : Feed) := (count y.1.1+1,y.2)

def item (v : Feed × ℕ) : Row :=
  let e := registration v.1.1.1 v.2
  (e.1,e.2,ranks v.1 e.2)

def headerFormula : Formula Bit header := by fixed_formula
def registrationFormula : Formula Bit (fun y : Feed => y.1.1.2.2.size) := by fixed_formula
def itemFormula : Formula Bit item := by fixed_formula

def readHeader (y : Feed) := Cost.bind (headerFormula.run y) ret

def gather := Fixed.both readHeader
  (table registrationFormula itemFormula (0,0,0,0,0,0))

theorem checkedGather : Checked Bit (fun y => keep y (gather y)) := by
  have read : Checked Bit (fun y => keep y (readHeader y)) :=
    .bind headerFormula.check (.value .arg)
  exact checkedBoth read (checkedTable registrationFormula itemFormula (0,0,0,0,0,0))

structure Suitable (y : Feed) : Prop where
  positive : 0 < y.2.2
  layout : ∃ h b, Near.Layout y.1.1 y.1.2.size h b
  bounded : ∀ i < y.1.2.size, ∀ t < 4, axis (ranks y i) t < y.2.1

structure Records (y : Feed) (s : File) : Prop where
  header : s.1 = Bins.header y
  length : entries s = y.1.1.2.2.size
  value : ∀ i < entries s, record s i = item (y,i)

variable {y : Feed} {s : File} {x : Epoch} {R : Rule x} {i j u : ℕ}

theorem gather_spec : ∃ C, ∀ y, Records y (gather y).1 ∧
    (gather y).2 ≤ C*(y.1.1.2.2.size+1) := by
  obtain ⟨H,head⟩ := headerFormula.bounded
  obtain ⟨D,rows⟩ := table_spec registrationFormula itemFormula (0,0,0,0,0,0)
  refine ⟨H+D+3,?_⟩
  intro y
  obtain ⟨data,cost⟩ := rows y
  have := head y
  simp only [gather,readHeader,Fixed.both,Cost.bind,ret,headerFormula.value]
  refine ⟨⟨rfl,data.size,?_⟩,?_⟩
  · intro i hi
    rw [record,data.cell _ (hi.trans_eq data.size),Option.getD_some]
  have h : H ≤ H*(y.1.1.2.2.size+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem Records.registered (h : Records y s) (hi : i < entries s) :
    registration y.1.1 i = (owner s i,row s i) := by
  rw [owner,row,h.value i hi]
  rfl

theorem Records.labels (h : Records y s) : Labels s y.1.1 := by
  refine ⟨?_,fun i hi => ⟨i,hi.trans_eq h.length,h.registered hi⟩⟩
  rw [owners,h.header]
  rfl

theorem Records.good (h : Records y s) (ok : Suitable y) : Good s := by
  obtain ⟨_,_,layout⟩ := ok.layout
  refine ⟨by rw [parts,h.header]; exact ok.positive,?_,?_⟩
  · intro i hi
    have bound := (layout.indices i (hi.trans_eq h.length)).1.2
    rw [h.registered hi] at bound
    rw [h.labels.count]
    exact Nat.lt_succ_of_le bound
  intro t ht i hi
  have small := (layout.indices i (hi.trans_eq h.length)).2
  rw [Bins.value,h.value i hi,range,h.header]
  exact ok.bounded _ small t ht

theorem Records.candidate (h : Records y s) :
    member y.1.1 u j ↔ ∃ i < entries s, owner s i = u ∧ row s i = j := by
  constructor
  · rintro ⟨i,hi,eq⟩
    have lt := hi.trans_eq h.length.symm
    rw [h.registered lt] at eq
    exact ⟨i,lt,Prod.mk.inj eq⟩
  rintro ⟨i,hi,rfl,rfl⟩
  exact h.labels.registered i hi

theorem Records.chosen (h : Records y (file x.1)) {l : ℕ} {P : ℕ → ℕ → Prop}
    (rule : ∀ i < Bins.length x.1, R.accepts l i ↔ P (owner (file x.1) i) (row (file x.1) i)) :
    R.Chosen l u j ↔ member y.1.1 u j ∧ P u j := by
  rw [h.candidate]
  constructor
  · rintro ⟨i,hi,rfl,rfl,m⟩
    exact ⟨⟨i,hi,rfl,rfl⟩,(rule i hi).mp m⟩
  rintro ⟨⟨i,hi,rfl,rfl⟩,m⟩
  exact ⟨i,hi,rfl,rfl,(rule i hi).mpr m⟩

end GMP.Near.Bins
