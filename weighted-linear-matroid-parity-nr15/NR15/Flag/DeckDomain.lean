import NR15.Flag.Deck

/-! Ledger fields encoded on sparse physical names. Hub slots are
separate and have no label pointer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Deck
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {L : Type} [DecidableEq L] {N n j : ℕ}
    {ι : Type} {T : ι → ℝ}

variable (d : I → Ledger F N L)
abbrev Cells (d : I → Ledger F N L) := Σ i, (d i).Slot


def up (i : Cells d) : Cells d := ⟨i.1,none⟩
def offset (i : I) : (d i).Slot → ℕ := extra 0 (fun j => j.val+1)
def rank (i : Cells d) : ℕ := place (d i.1).n i.2
def shade (s : I → ℤ) (i : Cells d) :=
  decide (extra (s i.1) (d i.1).tint i.2 = 1)
def wage (p : I → ℤ) (i : Cells d) := extra (p i.1) (d i.1).price i.2
def pointer (x : Input) (f : I → ℕ) (i : Cells d) :=
  extra 0 (fun j : Fin (d i.1).n => Bundle.token (row x (f i.1)).2 j.val) i.2
def payload (x : Input) (s p : I → ℤ) (f : I → ℕ) (e : Cells d → ℕ) (i : Cells d) : Info :=
  ((shade d s i,e (up d i)),(rank d i,wage d p i),pointer d x f i)

structure Source (d : I → Ledger F N L) (s p : I → ℤ) (f : I → ℕ)
    (e : Cells d → ℕ) (x : Input) : Prop where
  first : Function.Injective f
  list : Stack.Lists x.1 (names f)
  unique : Function.Injective e
  hub : ∀ i, (row x (f i)).1.1 = e ⟨i,none⟩
  color : ∀ i, (row x (f i)).1.2.1 = decide (s i = 1)
  price : ∀ i, (row x (f i)).1.2.2 = p i
  stores : ∀ i, Bundle.Stores (d i) (row x (f i)).2
  names : ∀ i (j : Fin (d i).n), Bundle.name (row x (f i)).2 j.val = e ⟨i,some j⟩

namespace Source
variable {d} {x : Input} {s p : I → ℤ} {f : I → ℕ} {e : Cells d → ℕ}
    (h : Source d s p f e x)
include h

theorem row_size (i : I) : width (x,f i) = (d i).n+1 :=
  congrArg Nat.succ (h.stores i).len

theorem domain : Flatten.Domain x Prod.fst width f (offset d) := by
  refine ⟨h.list,h.first,?_,?_,?_⟩
  · intro i
    simp [h.row_size,Ledger.Slot]
  · rintro i (_|j)
    · rw [h.row_size]; exact Nat.succ_pos _
    rw [h.row_size]
    exact Nat.succ_lt_succ j.isLt
  intro i j w
  rw [h.row_size] at w
  cases j with
  | zero => exact ⟨none,rfl⟩
  | succ j => exact ⟨some ⟨j,Nat.lt_of_succ_lt_succ w⟩,rfl⟩

theorem work : length x = Fintype.card (Cells d) + Fintype.card I := h.domain.total

end Source
end NR15.Flag.Ordered.Deck

