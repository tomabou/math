import NR53.HeavyPlan

/-! A tally taken before cropping is still the cardinality of the selected part after cropping. No position of that part may disappear. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Heavy
open Finset Nested
variable {n m i j o k : ℕ} {X : Grid Bool} {q : Mem Bool}
  {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

theorem count {e : Fin m → Fin n} {Y : Set (Fin m)}
    (inj : Function.Injective e)
    (hit : ∀ i, q (e i).val = true ↔ i ∈ Y)
    (all : ∀ k : Fin n, q k.val = true → ∃ i, e i = k) :
    size n q = Y.ncard := by
  let a := enumerate q n
  have t : Lists q n a := enumerate_spec q n
  have choose (k : Fin a.1) : ∃ i ∈ Y, (e i).val = a.2 k.val := by
    obtain ⟨r,b⟩ := t.valid _ k.isLt
    obtain ⟨i,h⟩ := all ⟨_,r⟩ b
    exact ⟨i,(hit i).mp (by rw [h];exact b),congrArg Fin.val h⟩
  choose f part val using choose
  have u : (Set.univ : Set (Fin a.1)).ncard = Y.ncard := by
    apply Set.ncard_congr (fun k _ => f k) (fun k _ => part k)
    · intro k l _ _ h
      apply Fin.ext
      apply t.inject _ k.isLt _ l.isLt
      exact (val _).symm.trans ((congrArg (fun i => (e i).val) h).trans (val _))
    intro i h
    obtain ⟨j,b,v⟩ := t.all _ (e i).isLt ((hit _).mpr h)
    exact ⟨⟨j,b⟩,Set.mem_univ _,inj (Fin.ext ((val _).trans v))⟩
  change a.1 = Y.ncard
  simpa only [Set.ncard_univ,Nat.card_fin] using u

theorem size_next {s₀ : State} (a : i < n) : (advance n q o s₀).1 i =
    if q i then size n q else s₀.1 i :=
  by simp only [advance,tab_in _ _ a]

end NR53.Heavy
