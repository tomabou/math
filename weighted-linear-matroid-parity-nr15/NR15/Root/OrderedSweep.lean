import NR15.Root.SymbolLog

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

/-- Sweep only dedicated transit rows. The omitted ones have already
given a zero observation under the current assignment. -/
inductive Sweep (F : Type) [Field F] (p : ℕ → Prop) (out : ℕ → Finset ℕ) :
    Finset ℕ → Finset ℕ → Log F → Prop where
  | stop {Z : Finset ℕ} (z : ∀ i ∈ Z, ¬p i) : Sweep F p out Z Z []
  | fire {Z Z' : Finset ℕ} {i : ℕ} {L : Log F}
      (m : i ∈ Z) (hit : p i) (top : ∀ j ∈ Z, i < j → ¬p j)
      (rest : Sweep F p out (Z.erase i) Z' L) :
      Sweep F p out Z Z' ((direct F i,out i)::L)

variable (w₀ : Sweep F p out Z Z' L)
include w₀
theorem Sweep.sub : Z' ⊆ Z := by
  induction w₀ with
  | stop => exact Subset.refl _
  | fire _ _ _ _ ih => exact ih.trans (erase_subset ..)

theorem Sweep.card : Z'.card + L.length = Z.card := by
  induction w₀ with
  | stop => simp
  | fire m _ _ _ ih =>
    rw [List.length_cons,Nat.add_succ,ih]
    exact card_erase_add_one m

theorem Sweep.none (k : Y = keep Z A) (t : award A L = none) :
    Y = keep Z' A ∧ ∀ i ∈ Y, ¬p i := by
  induction w₀ with
  | stop z => exact ⟨k,fun i m => z _ (mem_filter.mp (k ▸ m)).1⟩
  | @fire Z Z' i L m hit top rest ih =>
    rw [award,val_direct] at t
    split at t
    next v =>
      apply ih _ t
      rw [k]
      ext j
      simp only [keep,mem_filter,mem_erase]
      grind
    contradiction

theorem Sweep.some (k : Y = keep Z A) (t : award A L = some P) :
    ∃ i ∈ Y, p i ∧ (∀ j ∈ Y, i < j → ¬p j) ∧ P = out i := by
  induction w₀ with
  | stop => contradiction
  | @fire Z Z' i L m hit top rest ih =>
    rw [award,val_direct] at t
    split at t
    next v =>
      apply ih _ t
      rw [k]
      ext j
      simp only [keep,mem_filter,mem_erase]
      grind
    next z =>
      rw [k]
      exact ⟨i,mem_filter.mpr ⟨m,z⟩,hit,fun j a => top _ (mem_filter.mp a).1,
        (Option.some.inj t).symm⟩

omit w₀ in
theorem sweep_exists (F : Type) [Field F] (p : ℕ → Prop) (out : ℕ → Finset ℕ) (Z : Finset ℕ) :
    ∃ Z' L, Sweep F p out Z Z' L := by
  classical
  induction Z using Finset.strongInductionOn
  · rename_i Z ih
    let M := Z.filter p
    by_cases y : M.Nonempty
    · have h := M.max'_mem y
      obtain ⟨Z',L,q⟩ := ih _ (erase_ssubset (mem_filter.mp h).1)
      exact ⟨_,_,.fire (mem_filter.mp h).1 (mem_filter.mp h).2
        (fun _ t g x => g.not_ge (le_max' M _ (mem_filter.mpr ⟨t,x⟩))) q⟩
    exact ⟨_,_,.stop (fun j m t => y ⟨j,mem_filter.mpr ⟨m,t⟩⟩)⟩

end Symbol
end NR15.Root.Flag
