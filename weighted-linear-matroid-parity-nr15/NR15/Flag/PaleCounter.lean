import NR15.Flag.FringeTrace
import NR15.Flag.FringeExtend
import NR15.Flag.PaleComplete
import NR15.Flag.PaleFee
import NR15.Root.Trim

/-! For a pale addition only the blank slot and the old dark arms
can participate. Rank zero denotes the blank slot. The ranks of all
old arms are invariant under every preceding addition. -/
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


abbrev Handle := Packet × ℕ
def marked (x : Handle) (j : ℕ) :=
  decide (j = 0) || black x.1 (Bundle.count x.1-j)
def addr (x : Handle) (j : ℕ) :=
  if j = 0 then x.2 else name x.1 (Bundle.count x.1-j)
def tokenAt (x : Handle) (j : ℕ) :=
  Bundle.token x.1 (Bundle.count x.1-j)
def width (x : Handle) := Bundle.count x.1 + 1
def ids (x : Handle) : Ids := (width x,tab 0 (width x) id)
def active (x : Handle) := Stack.takeIf (marked x) (ids x) (width x)
abbrev Window := (Ids × Mem ℕ) × Handle
def ready (x : Handle) : Window := ((active x,(ids x).2),x)
def slots (x : Handle) := (range (width x)).filter (fun i => marked x i = true)

variable {x : Handle}
theorem total (x : Handle) : Stack.Lists (ids x) (range (width x)) := by
  refine ⟨?_,(card_range _).symm⟩
  ext i
  rw [support,mem_image]
  constructor
  · rintro ⟨j,t,rfl⟩
    exact mem_range.mpr ((tab_in 0 id (mem_range.mp t)).trans_lt (mem_range.mp t))
  intro t
  exact ⟨i,t,tab_in 0 id (mem_range.mp t)⟩

theorem names (x : Handle) : Stack.Lists (active x) (slots x) :=
  Chain.take_lists (total x) (marked x)

theorem inside (h : i ∈ slots x) : i < width x := mem_range.mp (mem_filter.mp h).1

theorem zero : 0 ∈ slots x := mem_filter.mpr
  ⟨mem_range.mpr (Nat.succ_pos _),by simp [marked]⟩

theorem weight (x : Handle) : (active x).1 ≤ width x :=
  Stack.take_len _ _ _

theorem present (h : i ∈ slots x) : i ∈ support (active x) :=
  (names x).1.symm ▸ h

theorem identity (h : i ∈ slots x) : (ready x).1.2 i = i :=
  tab_in _ id (inside h)

end NR15.Flag.Ordered.Pale.Counter

