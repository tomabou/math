import NR15.Flag.PassPrepared
import NR15.Flag.CDQBill

/-! Select an interval of probe timestamps by one scan over
the color's global address space. The selected rows of disjoint
intervals have disjoint names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Wave
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ} {δ : ℝ}


abbrev Bank (F : Type) := ℕ × Patch.Mask F
def due (B : Bank F) := B.2.2.1
def ranges (B : Bank F) (a b j : ℕ) := j < B.1 ∧ a ≤ due B j ∧ due B j < b
def live (B : Bank F) (a b : ℕ) :=
  (range B.1).filter fun j => a ≤ due B j ∧ due B j < b
def chosen (B : Bank F) (a b j : ℕ) :=
  decide (a ≤ due B j) && decide (due B j < b)
def ids (B : Bank F) (a b : ℕ) := NR53.enumerate (chosen B a b) B.1

variable {B : Bank F}

theorem inside : i ∈ live B a b ↔ ranges B a b i := by
  rw [live,mem_filter,mem_range,ranges]

theorem lists : NR53.Lists (chosen B a b) B.1 (ids B a b) := enumerate_spec _ _

theorem selects (h : i < (ids B a b).1) : ranges B a b ((ids B a b).2 i) := by
  obtain ⟨u,v⟩ := lists.valid i h
  exact ⟨u,by simpa [chosen] using v⟩

theorem gives (h : ranges B a b i) : ∃ j < (ids B a b).1, (ids B a b).2 j = i :=
  lists.all _ h.1 (by simpa [chosen] using h.2)

theorem injective : Set.InjOn (ids B a b).2 (range (ids B a b).1) :=
  fun i u j w => lists.inject i (mem_range.mp u) j (mem_range.mp w)

theorem length : (ids B a b).1 = #(live B a b) := by
  have e : (range (ids B a b).1).image (ids B a b).2 = live B a b := by
    ext i
    rw [mem_image,inside]
    constructor
    · rintro ⟨_,m,rfl⟩; exact selects (mem_range.mp m)
    intro h; obtain ⟨j,v,z⟩ := gives h
    exact ⟨j,mem_range.mpr v,z⟩
  rw [← e,card_image_of_injOn injective,card_range]

theorem split (B : Bank F) (h : a ≤ b) (q : b ≤ c) :
    #(live B a c) = #(live B a b) + #(live B b c) := by
  have e : live B a c = live B a b ∪ live B b c := by
    ext i; simp only [mem_union,inside,ranges]; omega
  have d : Disjoint (live B a b) (live B b c) :=
    disjoint_left.mpr fun _ p r => (inside.mp p).2.2.not_ge (inside.mp r).2.1
  rw [e,card_union_of_disjoint d]

theorem bound (B : Bank F) (a b : ℕ) : #(live B a b) ≤ B.1 :=
  (card_le_card (filter_subset _ _)).trans (card_range _).le

end NR15.Flag.Ordered.Bottom.Pass.Wave
