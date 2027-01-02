import NR53.ScanIds
import NR15.Flag.MergeRun
import NR15.Flag.Scatter

/-! Sort an enumerated set while retaining its old-to-new
position map. Prices need not be distinct. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Merge
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w : ℕ}
    {q : Mem ℤ} {x g : Mem ℕ}
    {ι : Type*} {T : ι → ℝ}

open Numerical

abbrev Source := Ids × Mem ℤ
abbrev Index := Ids × Mem ℕ

def lookup (s : Source) := sort s.2 s.1.1
def inverse (n : ℕ) (v : Mem ℕ) := scatter n v id (fun _ => 0)
def rename (d : Ids) (v : Mem ℕ) :=
  ((d.1,tab 0 d.1 (d.2 ∘ v)),inverse d.1 v)
def output (s : Source) : Index := rename s.1 (lookup s)

variable {s : Source} {v : Mem ℕ}

theorem inverse_at (h : Perm n v) (u : i < n) :
    inverse n v (v i) = i :=
  scatter_on (dest:=v) (f:=id) u fun _ p e =>
    (h.inj (mem_range.mpr u) (mem_range.mpr p) e).symm

theorem at_sorted (h : i < s.1.1) :
    (output s).1.2 i = s.1.2 (lookup s i) :=
  tab_in _ _ h

theorem inv (h : i < s.1.1) :
    (output s).2 i < s.1.1 ∧ lookup s ((output s).2 i) = i := by
  obtain ⟨j,w,p⟩ := (perm s.2 _).covers i h
  have e : (output s).2 i = j := by
    rw [← p]; exact inverse_at (perm _ _) w
  rw [e]; exact ⟨w,p⟩

theorem align (h : i < s.1.1) : (output s).1.2 ((output s).2 i) = s.1.2 i := by
  rw [at_sorted (inv h).1,(inv h).2]

theorem paid_inverse {z : ι → ℕ × Mem ℕ} (b : Budget T)
    (u : ∀ i, ((z i).1:ℝ) ≤ T i) :
    Paid F z (fun i => inverse (z i).1 (z i).2) T :=
  pay_scatter Fixed.var.fst (Fixed.var.fst.snd.get Fixed.var.snd)
    Fixed.var.snd (Fixed.num 0).empty b u

theorem paid_rename {z : ι → Ids × Mem ℕ} (b : Budget T)
    (u : ∀ i, ((z i).1.1:ℝ) ≤ T i) :
    Paid F z (fun i => rename (z i).1 (z i).2) T := by
  have r := Fixed.var (F:=F) (X:=(Ids × Mem ℕ) × ℕ)
  have k := r.fst.fst.snd.get (r.fst.snd.get r.snd)
  have v := Paid.input (F:=F) (a:=z) (T:=T)
  exact (v.fst.fst.pair (Fixed.var.fst.fst.payTab (Fixed.num 0) k z b u)).pair
    ((v.fst.fst.pair v.snd).seq (paid_inverse b u))

theorem paid_output {z : ι → Source} :
    Paid F z (output ∘ z) (fun i => price (z i).1.1) := by
  have v := Paid.input (F:=F) (a:=z) (T:=fun i => price (z i).1.1)
  exact (v.fst.pair ((v.fst.fst.pair v.snd).seq paid_sort)).seq
    (paid_rename (fun _ => floor _) (fun _ => base _))

end NR15.Flag.Merge
