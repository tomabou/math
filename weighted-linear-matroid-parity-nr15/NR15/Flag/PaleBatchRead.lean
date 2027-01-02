import NR15.Flag.PaleBatch

/-! Random access to the result of a bulk pale-pair pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Batch
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


def axisAt (F : Type) [Field F] (N i : ℕ) : Fin N → F := fun j =>
  if j.val = i then 1 else 0

def vector (N : ℕ) (w : Fix F) :=
  w.1.1 • axisAt F N w.2.2 - w.1.2 • axisAt F N w.2.1
def column (N : ℕ) (x : Input F) (i : ℕ) :=
  vector N (codes (bundle x) i)
def marks (d : Ledger F N L) (x : Input F) (src : ℕ → L) (i : ℕ) :=
  Counter.labels d (read (bundle x) i).1 ∪ {src (i/2)}
def estimate (w : Fix F) (v : Mem F) :=
  w.1.1 * v w.2.2 - w.1.2 * v w.2.1

variable {x : Input F} {a : Fin N}
theorem axis : axisAt F N a.val = Skew.axis F a := by
  ext j
  simp [axisAt,Skew.axis,Pi.single_apply,Fin.val_inj]

theorem exact_value {w : Fix F} {v : Mem F} {φ : Module.Dual F (Fin N → F)}
    (l : v w.2.1 = φ (axisAt F N w.2.1))
    (r : v w.2.2 = φ (axisAt F N w.2.2)) : estimate w v = φ (vector N w) := by
  rw [estimate,vector,l,r,map_sub,map_smul,map_smul]
  rfl

theorem even (h : i < pairs x) :
    read (bundle x) (2*i) = (Counter.emit (Counter.ready (handle x),(row x i).1)).1 := by
  rw [read,ite_eq_left (by omega : 2*i%2 = 0),show 2*i/2=i by omega]
  exact congrArg Prod.fst (tab_in (empty,empty)
    (fun i => Counter.emit (Counter.ready (handle x),(row x i).1)) h)

theorem odd (h : i < pairs x) :
    read (bundle x) (2*i+1) = (Counter.emit (Counter.ready (handle x),(row x i).1)).2 := by
  rw [read,ite_eq_right (by omega : (2*i+1)%2 ≠ 0),show (2*i+1)/2=i by omega]
  exact congrArg Prod.snd (tab_in (empty,empty)
    (fun i => Counter.emit (Counter.ready (handle x),(row x i).1)) h)

theorem shape (h : j < width x) :
    column N x j = (read (bundle x) j).2.1 • axisAt F N (row x (j/2)).2.1.2.1 -
      (read (bundle x) j).2.2 • axisAt F N (row x (j/2)).2.1.1 := by
  rw [column,codes,tab_in _ _ (show j < width (bundle x).1 from h)]
  rfl

theorem amount (h : j < width x) :
    rates (bundle x) j = (if (read (bundle x) j).2.1 = 0 then (row x (j/2)).2.2.2.1
      else (row x (j/2)).2.2.2.2) + (row x (j/2)).2.2.1 :=
  tab_in _ (price (bundle x)) h

end NR15.Flag.Ordered.Pale.Batch

