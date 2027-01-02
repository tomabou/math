import NR15.Flag.PaleTrialPay
import NR15.Flag.PaleTrialCorrect

/-! Read a new pair from its two rows against the short directory.
Only one scalar source row and the old stem are needed besides the
two cross rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR15.Root Finset NR15.Run
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {e : I → ℕ} {i j k : I}

abbrev Contacts (F : Type) :=
  (Ids × Mem ℕ) × (ℕ × Mem F) × (F × Mem F) × F × Mem F
abbrev Emitted (F : Type) := ℕ × F × F

namespace Contacts
variable (x : Contacts F)
def row (x : Contacts F) (y : F × Mem F) (i : ℕ) :=
  if i = x.2.1.1 then y.1 else y.2 i - x.2.1.2 i * y.2 x.2.1.1
def column (y : F × Mem F) := DNS.Stack.spread x.1.1 (fun _ => 0) (row x y)
def gather : Trial F := (x.1,column x x.2.2.1,column x x.2.2.2)
def emit (i : ℕ) : Emitted F := (i,row x x.2.2.1 i,row x x.2.2.2 i)
def records : Emitted F × Emitted F :=
  let z := Trial.choose (gather x)
  (emit x z.1,emit x z.2)

structure Stored (x : Contacts F) (e : I → ℕ) (r : I → ℕ) (f : I → Prop) (a b : I → F) : Prop where
  has : ∃ i, f i
  listed : DNS.Stack.Lists x.1.1 ((univ.filter f).image e)
  rank : ∀ i, f i → x.1.2 (e i) = r i
  first : ∀ i, f i → row x x.2.2.1 (e i) = a i
  second : ∀ i, f i → row x x.2.2.2 (e i) = b i

variable {x} (t : Stored x e r f a b)
include t
theorem value (k : I) (d : f k) : emit x (e k) = (e k,a k,b k) := by
  rw [emit,t.first _ d,t.second _ d]

theorem readout :
    ∃ i j, f i ∧ f j ∧ records x = ((e i,a i,b i),(e j,a j,b j)) ∧ Picked r f a b i j := by
  have l (k : I) (d : f k) : e k ∈ DNS.RangeCheck.support x.1.1 :=
    t.listed.1.symm ▸ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,d⟩,rfl⟩)
  have u : Trial.Stored (gather x) e r f a b :=
    ⟨t.has,t.listed,t.rank,fun k d => (DNS.Stack.spread_on (l k d)).trans (t.first _ d),
      fun k d => (DNS.Stack.spread_on (l k d)).trans (t.second _ d)⟩
  obtain ⟨i,j,g,h,v,w⟩ := Trial.picks u
  exact ⟨i,j,g,h,by simp [records,v,value t i g,value t j h],w⟩
end Contacts
end NR15.Flag.Ordered.Pale
