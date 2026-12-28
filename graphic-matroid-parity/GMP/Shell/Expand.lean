import GMP.Shell.Summary
import GMP.Shell.Construct

/-!
# Reading a physical slot of the expanded table
-/

namespace GMP.Shell.Layout

open GMP.Cost GMP.Reduction.ArrayCode

def extraAt (a : Table) (b : Directory) (n ℓ i : ℕ) :=
  Cost.bind (Cost.read b.1.2 i 0) fun p =>
  Cost.bind (digit a p) fun H =>
  Cost.bind (Cost.read b.1.1 H 0) fun o =>
  Cost.bind (Cost.sub i o) fun k =>
  Cost.bind (Cost.add k 1) fun j =>
  zeroAt a b.2 n ℓ H j o

def record (a : Table) (b : Directory) (n twice ℓ r : ℕ) :=
  branch (Cost.lt r n)
    (fun _ => mainAt a b.1.1 n twice ℓ r)
    (fun _ => Cost.bind (Cost.sub r n) fun i => extraAt a b n ℓ i)

variable {a : Table} {b : Directory} {m ℓ H j : ℕ}

theorem read_name (a : Table) (r : ℕ) :
    Cost.read a r Position.blank = (atName a r,1) := rfl

theorem Summary.read_base (h : Summary a m ℓ b) (lim : H < a.size) :
    Cost.read b.1.1 H 0 = (base a m H,1) :=
  Prod.ext (h.grouped.offsets.atDigit _ lim) rfl

theorem Summary.read_depth (h : Summary a m ℓ b) (lim : H < a.size) :
    Cost.read b.2 H 0 = (depth a ℓ H a.size,1) :=
  Prod.ext (h.heights.contents _ lim) rfl

theorem unitAt_spec (fit : Fits a m ℓ) (h : Summary a m ℓ b) (r : ℕ) (hr : r < a.size) :
    let z := unitAt a b.1.1 a.size ℓ r (atName a r)
    z.1 = (if (atName a r).scanned = true ∧ step a ℓ r ≠ 0 ∧ odd (atName a (owner a r))
      then shellRecord a m ℓ (owner a r) (step a ℓ r) r 3 else Meta.blank) ∧ z.2 ≤ 37 := by
  obtain ⟨eq,price⟩ := guarded_spec a m ℓ (owner a r) (step a ℓ r) r 3
  have rd := h.read_base (fit.names r hr)
  unfold owner at rd
  by_cases scan : (atName a r).scanned = true <;> by_cases empty : step a ℓ r = 0 <;>
    simp only [step,height,owner] at * <;>
    simp [unitAt,branch,ret,Cost.bind,read_name,Cost.sub,Cost.eq,rd,scan,empty,eq]
  exact ⟨rfl,by omega⟩

theorem mainAt_spec (fit : Fits a m ℓ) (h : Summary a m ℓ b) (r : ℕ) (hr : r < a.size) :
    let z := mainAt a b.1.1 a.size (2*m) ℓ r
    z.1 = main a m ℓ r ∧ z.2 ≤ 44 := by
  obtain ⟨ue,up⟩ := unitAt_spec fit h r hr
  obtain ⟨de,dp⟩ := directAt_spec a m r
  by_cases zero : r = 0
  · simp [mainAt,Cost.eq,branch,ret,zero,main]
  by_cases src : (atName a r).source = true
  · simp [mainAt,branch,Cost.bind,Cost.eq,ret,read_name,main,zero,src]
  by_cases no : (atName a r).shell = 0 <;>
    simp [mainAt,branch,Cost.bind,Cost.eq,ret,read_name,main,zero,src,no,de,ue,owner] <;> omega

theorem zeroAt_spec (h : Summary a m ℓ b) (lim : H < a.size) (j : ℕ) :
    let z := zeroAt a b.2 a.size ℓ H j (base a m H)
    z.1 = extra a m ℓ H j ∧ z.2 ≤ 34 := by
  obtain ⟨eq,price⟩ := guarded_spec a m ℓ H j 0 4
  by_cases zero : H = 0
  · simp [zeroAt,branch,Cost.eq,ret,zero,extra]
  by_cases ok : j ≤ depth a ℓ H a.size <;>
    simp [zeroAt,branch,Cost.eq,ret,extra,zero,Cost.bind,h.read_depth lim,Cost.le,
      read_name,ok,eq]
  omega

theorem extraAt_spec (h : Summary a m ℓ b) (lim : H < a.size) (pos : 0 < j)
    (count : j ≤ (labels a m H).length) :
    let z := extraAt a b a.size ℓ (base a m H+(j-1))
    z.1 = extra a m ℓ H j ∧ z.2 ≤ 49 := by
  let i := base a m H+(j-1)
  have read : Cost.read b.1.2 i 0 = (load b.1.2 i,1) := rfl
  have d : digit a (load b.1.2 i) = (H,6) :=
    Prod.ext (h.grouped.slot lim (p := j-1) (show j-1 < (labels a m H).length by omega)) rfl
  have eq : i-base a m H+1 = j := by unfold i; omega
  obtain ⟨correct,price⟩ := zeroAt_spec h lim j
  change (extraAt a b a.size ℓ i).1 = _ ∧ (extraAt a b a.size ℓ i).2 ≤ _
  simp only [extraAt,Cost.bind,read,d,h.read_base lim,Cost.sub,Cost.add,eq,correct]
  exact ⟨trivial,by omega⟩

theorem Summary.cover (h : Summary a m ℓ b) {r : ℕ} (ge : a.size ≤ r) (lt : r < a.size + m) :
    ∃ H < a.size, ∃ j, 0 < j ∧ j ≤ (labels a m H).length ∧ r = first a m H j := by
  obtain ⟨bound,lo,hi⟩ := h.grouped.locate (i := r-a.size) (by rw [List.length_range]; omega)
  let H := (digit a (load b.1.2 (r-a.size))).1
  change base a m H ≤ r-a.size at lo
  change r-a.size < base a m H + (labels a m H).length at hi
  exact ⟨H,bound,r-a.size-base a m H+1,by omega,by omega,by unfold first; omega⟩

theorem record_main (fit : Fits a m ℓ) (h : Summary a m ℓ b) {r : ℕ} (hr : r < a.size) :
    let z := record a b a.size (2*m) ℓ r
    z.1 = main a m ℓ r ∧ z.2 ≤ 53 := by
  obtain ⟨ok,c⟩ := mainAt_spec fit h r hr
  simp [record,branch,Cost.lt,hr,ok]
  omega

theorem record_extra (h : Summary a m ℓ b) (lim : H < a.size) (pos : 0 < j)
    (count : j ≤ (labels a m H).length) :
    let z := record a b a.size (2*m) ℓ (first a m H j)
    z.1 = extra a m ℓ H j ∧ z.2 ≤ 53 := by
  obtain ⟨ok,c⟩ := extraAt_spec h lim pos count
  simp [record,branch,Cost.lt,first,Cost.bind,Cost.sub,ok]
  omega

end GMP.Shell.Layout
