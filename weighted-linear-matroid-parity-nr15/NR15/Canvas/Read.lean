import NR15.Canvas.Kernel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}

abbrev Lookup (F : Type) := Pack F × ℕ × ℕ
def base (v : Lookup F) :=
  let i := v.2.1
  let j := v.2.2
  v.1.2.1 (i+1) i * v.1.1.column i j
def addend (v : Lookup F) (k : ℕ) := v.1.2.2 v.2.1 k * v.1.1.contact k v.2.2

theorem scanned (v : Lookup F) (n : ℕ) :
    scan (base v) (fun t z => z + addend v t) n =
      base v + dot v.1.2.2 v.1.1.contact n v.2.1 v.2.2 := by
  change _ = base v + ∑ t : Fin n, addend v t.val
  rw [Fin.sum_univ_eq_sum_range (addend v)]
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ,add_assoc]

theorem pay_val (y : ι → Lookup F) (h : Budget T)
    (a : ∀ i, ((y i).1.1.d:ℝ) ≤ T i) :
    Paid F y (fun i => val (y i).1 (y i).2.1 (y i).2.2) T := by
  have b : Fixed F (fun v : Lookup F => base v) := by circuit
  have r : Fixed F (fun v : (Lookup F × ℕ) × F => v.2 + addend v.1.1 v.1.2) := by circuit
  have c := (Fixed.var.fst.fst.fst.fst.payScan b r y h a).congr (fun i => scanned _ _)
  have f : Fixed F (fun v : Lookup F × F =>
      if v.1.1.1.loc v.1.2.2 < v.1.2.1+1 then
        v.1.1.2.1 (v.1.2.1+1) (v.1.1.1.loc v.1.2.2) else v.2) := by circuit
  exact (Paid.input.pair c).thenFixed f h


end NR15.Canvas
