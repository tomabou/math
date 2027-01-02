import NR15.Flag.RatioBlock

/-! Locate the current correction block from the initial_segment count. The
array of block identifiers is built in the same scan as the stack
of first identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ratio
open NR53 NR15.Run NR15.Root DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {a : ι → ℕ × Mem F}
    {q : ℕ → F} {i j n : ℕ}

def position (q : Mem F) (i : ℕ) := (sample q i).1-1

theorem initial_segment (q : Mem F) (h : i ≤ n) :
    (sample q i).1 ≤ (sample q n).1 ∧
      ∀ j < (sample q i).1, (sample q n).2 j = (sample q i).2 j := by
  induction n with
  | zero => have := Nat.eq_zero_of_le_zero h; subst i; exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ n ih =>
    by_cases e : i = n+1
    · subst i; exact ⟨le_rfl,fun _ _ => rfl⟩
    obtain ⟨b,g⟩ := ih (by omega)
    rw [show sample q (n+1) = stepIndex q n (sample q n) from rfl,stepIndex]
    split
    · exact ⟨Nat.le_succ_of_le b,fun j t => (store_other _ _ (t.trans_le b).ne).trans (g j t)⟩
    exact ⟨b,g⟩

theorem located (q : Mem F) (h : i < n) :
    position q i < (index q n).1 ∧ start q i = (index q n).2 (position q i) := by
  have a := sampled q i
  have b : position q i < (sample q i).1 :=
    Nat.sub_lt (a.first (Nat.succ_pos _)).1 zero_lt_one
  rw [index,ite_eq_right (show n ≠ 0 by omega)]
  obtain ⟨p,u⟩ := initial_segment (i:=i) (n:=n-1) q (by omega)
  exact ⟨b.trans_le p,a.last.symm.trans (u _ b).symm⟩

abbrev State := Stack × Mem ℕ
def update (q : Mem F) (i : ℕ) (x : State) : State :=
  let y := stepIndex q i x.1
  (y,store x.2 (i+1) (y.1-1))
def catalog (q : Mem F) := scan (Stack.zero.push 0,fun _ => 0) (update q)

theorem stack (q : Mem F) (n : ℕ) : (catalog q n).1 = sample q n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (stepIndex q n) ih

theorem slot (q : Mem F) (h : i ≤ n) : (catalog q n).2 i = position q i := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]; rfl
  | succ n ih =>
    change store (catalog q n).2 (n+1) ((stepIndex q n (catalog q n).1).1-1) i = _
    rw [stack]
    by_cases e : i = n+1
    · subst i; rw [store_same]; rfl
    exact (store_other _ _ e).trans (ih (by omega))

theorem paid_catalog (t : Budget T) (b : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => catalog (a i).2 (a i).1) T :=
  payScan Fixed.var.fst
    (show Fixed F (fun _ : ℕ × Mem F => (Stack.zero.push 0,fun _ : ℕ => 0)) by circuit)
    (show Fixed F (fun z : ((ℕ × Mem F) × ℕ) × State => update z.1.1.2 z.1.2 z.2)
      by circuit) t b

end NR15.Flag.Ratio
