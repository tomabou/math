import NR15.Flag.PaleCounter

/-! The only contributing slots are always exactly the old
dark arms and the blank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Counter
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


def enabled (d : Ledger F N L) (i : d.Slot) :=
  i = none ∨ extra 0 d.tint i = 1
def visible (d : Ledger F N L) := (univ.filter (enabled d)).image (place d.n)
def labels (d : Ledger F N L) (j : ℕ) :=
  if t : j ≠ 0 ∧ j ≤ d.n then d.marks ⟨d.n-j,by omega⟩ else ∅

theorem inject (n : ℕ) : Function.Injective (place n) := by
  rintro (_|i) (_|j) h <;> simp only [place] at h
  · rfl
  · omega
  · omega
  exact congrArg some (Fin.ext (by omega))

theorem label (i : d.Slot) : labels d (place d.n i) = d.issues i := by
  rcases i with _|i
  · simp [labels,place,Ledger.issues,extra]
  rw [labels,place,dite_eq_left (by omega : d.n-i.val ≠ 0 ∧ d.n-i.val ≤ d.n)]
  apply congrArg d.marks; apply Fin.ext; exact Nat.sub_sub_self i.isLt.le

theorem accept (i : d.Slot) (h : enabled d i) : place d.n i ∈ visible d :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

variable {x : Handle} (g : Stores d x.1)
include g

theorem physical (i : Fin d.n) : marked x (place d.n (some i)) = true ↔ d.tint i = 1 := by
  rw [marked,place,g.len,g.color,Nat.sub_sub_self i.isLt.le]
  have m : d.n-i.val ≠ 0 := by omega
  simp [m,TF.tone]

theorem listed : slots x = visible d := by
  ext i
  constructor
  · intro t
    have u := inside t
    rw [width,g.len] at u
    by_cases e : i = 0
    · rw [e]; exact accept none (.inl rfl)
    let j : Fin d.n := ⟨d.n-i,by omega⟩
    have a : place d.n (some j) = i := Nat.sub_sub_self (Nat.le_of_lt_succ u)
    exact mem_image.mpr ⟨some j,mem_filter.mpr ⟨mem_univ _,.inr
      ((physical g j).mp (a ▸ (mem_filter.mp t).2))⟩,a⟩
  intro t
  obtain ⟨_|j,h,rfl⟩ := mem_image.mp t
  · exact zero
  have c : d.tint j = 1 := (mem_filter.mp h).2.resolve_left (Option.some_ne_none _)
  exact mem_filter.mpr ⟨mem_range.mpr (by rw [width,g.len,place];omega),(physical g _).mpr c⟩

end NR15.Flag.Ordered.Pale.Counter

