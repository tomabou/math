import NR15.Flag.RatioIndex

/-! Adjacent representative positions delimit one block of inputs,
including positions at which the multiplier itself is zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ratio
open NR53 NR15.Run NR15.Root DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {a : ι → ℕ × Mem F}
    {q : ℕ → F} {i j n : ℕ}

variable {x : Stack} {k : ℕ}

theorem Sorted.lt (b : Sorted q n x) (u : i < j) (v : j < x.1) :
    x.2 i < x.2 j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|u
    · exact b.increasing _ v
    exact (ih u (by omega)).trans (b.increasing _ v)

theorem Sorted.block (b : Sorted q n x) (g : j+1 < x.1)
    (u : x.2 j ≤ i) (v : i < x.2 (j+1)) :
    start q i = x.2 j := by
  have w := (b.links j g).2
  have c := b.fixed j (by omega)
  exact le_antisymm ((mono q (show i ≤ x.2 (j+1)-1 by omega)).trans_eq w)
    (c.symm.trans_le (mono q u))

theorem Sorted.next (b : Sorted q n x) (g : j+1 < x.1)
    (u : start q i = x.2 j) : i < x.2 (j+1) := by
  by_contra! v
  have c := b.fixed _ g
  exact (b.increasing j g).not_ge (c.symm.trans_le ((mono q v).trans_eq u))

theorem Sorted.unique (b : Sorted q n x) (u : i < x.1) (v : j < x.1) :
    x.2 i = x.2 j ↔ i = j := by
  refine ⟨fun h => ?_,fun h => congrArg _ h⟩
  rcases lt_trichotomy i j with a|a|a
  · exact ((b.lt a v).ne h).elim
  · exact a
  exact ((b.lt a u).ne h.symm).elim

theorem sample_exists (q : Mem F) (h : i ≤ n) :
    ∃ j < (sample q n).1, start q i = (sample q n).2 j := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    exact ⟨0,Nat.zero_lt_one,by rw [e]; rfl⟩
  | succ n ih =>
    by_cases u : i = n+1
    · subst i
      have a := sampled q (n+1)
      exact ⟨_,Nat.sub_lt (a.first (Nat.succ_pos _)).1 zero_lt_one,a.last.symm⟩
    obtain ⟨j,w,g⟩ := ih (by omega)
    change ∃ j < (stepIndex q n (sample q n)).1, start q i = (stepIndex q n (sample q n)).2 j
    unfold stepIndex
    split
    · exact ⟨j,Nat.lt_succ_of_lt w,g.trans (store_other _ _ w.ne).symm⟩
    exact ⟨j,w,g⟩

theorem exists_slot (q : Mem F) (h : i < n) :
    ∃ j < (index q n).1, start q i = (index q n).2 j := by
  rw [index,ite_eq_right (show n ≠ 0 by omega)]
  exact sample_exists q (by omega)

theorem pay_index (t : Budget T) (u : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => index (a i).2 (a i).1) T := by
  let f := fun z : ℕ × Mem F => z.1-1
  have h := payScan (show Fixed F f by unfold f; circuit)
    (show Fixed F (fun _ : ℕ × Mem F => Stack.zero.push 0) by circuit)
    (show Fixed F (fun z : ((ℕ × Mem F) × ℕ) × Stack => stepIndex z.1.1.2 z.1.2 z.2)
      by circuit) t (a:=a) (fun i => (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (u i))
  exact (Paid.input.pair h).thenFixed
    (show Fixed F (fun z : (ℕ × Mem F) × Stack => if z.1.1 = 0 then Stack.zero else z.2) by circuit) t

end NR15.Flag.Ratio
