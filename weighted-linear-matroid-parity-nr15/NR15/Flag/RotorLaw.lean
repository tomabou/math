import NR15.Flag.RotorLog

/-! To verify a single step it suffices to verify the increments,
the writes to fresh addresses, and the equalities off both. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {t n i j k l o m r s q : ℕ} {z : Meta F} {w : Mem ℕ} {live₀ : ℕ → Prop}
    {G H : Mem F} {Q : Query F} {b : Bool}
    {a : Plan F} {x : Book F} {T : ℕ → Grid F}


def residual (Q : Query F) (i : ℕ) :=
  ∃ j ∈ Numerical.Choice.keys (Query.list Q), Query.target Q j = i

def unchanged (Q : Query F) (live₀ : ℕ → Prop) (b : Bool) (G H : Mem F) :=
  ∀ i, ¬ live₀ i → (b = false → ¬residual Q i) → G i = H i

theorem verify
    (rates : ∀ m : Mem F, (∀ i, ¬live₀ i → m i = G i) →
      ∀ i, live₀ i → G i + signed b (rateAt z n (w i) Q m) = H i)
    (keep : unchanged Q live₀ b G H)
    (write : b = false → ∀ m : Mem F, (∀ i, ¬live₀ i → m i = G i) →
      ∀ j ∈ Numerical.Choice.keys (Query.list Q),
        ¬live₀ (Query.target Q j) ∧ Query.run Q m (Query.target Q j) = H (Query.target Q j)) :
    Effect z n w live₀ Q b G H := by
  intro m h
  refine ⟨rates m h,fun i => ?_⟩
  cases b
  · change Query.run Q m i = _
    by_cases t : residual Q i
    · obtain ⟨j,v,rfl⟩ := t
      obtain ⟨r,u⟩ := write rfl m h _ v
      rw [ite_eq_right r]
      exact u
    rw [Query.off (fun j v e => t ⟨j,v,e.symm⟩)]
    split
    · rfl
    next r => exact (h _ r).trans (keep _ r (fun _ => t))
  change m i = _
  split
  · rfl
  next r => exact (h _ r).trans (keep _ r (by simp))

theorem traversal {old new : F} (v : F)
    (a : old + v = new) (h : G i = if b then new else old)
    (g : H i = if b then old else new) : G i + signed b v = H i := by
  rw [h,g,signed]
  cases b
  · exact a
  change new + -v = old
  rw [← a,add_neg_cancel_right]

end NR15.Flag.Journal

