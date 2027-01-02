import NR15.Flag.BlockSpread

/-! Scatter selected local columns to their physical names. Only the
names reached by the enumeration are overwritten. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
variable {F I X Y : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T U : ι → ℝ} {a : ι → X}
    {l r : X → Stack} {b : X → Mem Y} {g : X × ℕ → Y}

variable {dest : ℕ → ℕ} {f m : Mem Y} {n i j : ℕ}

def scatter (n : ℕ) (dest : ℕ → ℕ) (f m : Mem Y) :=
  scan m (fun k r => store r (dest k) (f k)) n

theorem scatter_off (h : ∀ k < n, j ≠ dest k) :
    scatter n dest f m j = m j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (store_other _ _ (h n (Nat.lt_succ_self _))).trans
      (ih fun k u => h k (by omega))

theorem scatter_on (h : i < n) (e : ∀ k < n, dest i = dest k → f k = f i) :
    scatter n dest f m (dest i) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (scatter n dest f m) (dest n) (f n) (dest i) = _
    by_cases d : dest i = dest n
    · rw [d,store_same,e n (Nat.lt_succ_self _) d]
    have u : i < n := lt_of_le_of_ne (Nat.le_of_lt_succ h) (mt (congrArg dest) d)
    exact (store_other _ _ d).trans (ih u fun k hk => e k (by omega))

theorem pay_scatter {n : X → ℕ} {d : X × ℕ → ℕ}
    (fn : Fixed F n) (fd : Fixed F d) (ff : Fixed F g) (fm : Fixed F b)
    (t : Budget T) (w : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => scatter (n (a i)) (fun j => d (a i,j)) (fun j => g (a i,j)) (b (a i))) T :=
  payScan fn fm (Fixed.var.snd.put (Fixed.var.fst.seq fd) (Fixed.var.fst.seq ff)) t w

end NR15.Flag.Numerical
