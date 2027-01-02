import NR15.Flag.PortConditions
import NR15.Flag.MixCanopy
/-! Joining the numerical recipes for a segment. Each row
offers full and interior aliases. The pale output group is
skipped when the segment is evaluated backwards. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}


abbrev Page (F : Type) := (Bool × Mix.Shelf × Mix.Shelf) × Mem (Lace.Item F)
abbrev Script (F : Type) := (ℕ × Mem (Page F)) × Bool × Bool
def select (x : Page F) (b c first : Bool) : Ids :=
  if b && x.1.1 then (0,fun _ => 0)
  else Mix.get (if first then x.1.2.1 else x.1.2.2) c

def slots (x : Script F) := Mix.consecutive x.1.1
def names (x : Script F) (i : ℕ) :=
  select (x.1.2 i) x.2.1 x.2.2 (decide (i=0))
def size (x : Script F × ℕ) := (names x.1 x.2).1
def code (x : (Script F × ℕ) × ℕ) := (names x.1.1 x.1.2).2 x.2
def value (x : (Script F × ℕ) × ℕ) := (x.1.1.1.2 x.1.2).2 (code x)
def zero (F : Type) [Field F] : Lace.Item F := ((0,0),(0,0),0,0)
def recipe (x : Script F) : Lace.Recipe F :=
  Flatten.table slots size (fun _ => zero F) code value x
def effort (x : Script F) := ∑ i ∈ range x.1.1, ((names x i).1+1)

variable {z : Script F}
theorem slot_at (l : i < z.1.1) : Flatten.key slots z i = (z,i) :=
  Prod.ext rfl (tab_in 0 id l)

theorem measure (z : Script F) :
    (∑ i ∈ range (slots z).1, (size (Flatten.key slots z i)+1)) = effort z := by
  refine sum_congr rfl ?_
  intro i h
  rw [slot_at (mem_range.mp h)]
  rfl

theorem effort_eq (z : Script F) : effort z = (recipe z).1.1 + z.1.1 := by
  rw [← measure,recipe,Flatten.table,Flatten.size_built,sum_add_distrib,sum_const,card_range]
  simp [slots,Mix.consecutive]

theorem mem : i ∈ Tile.names (recipe z).1 ↔ ∃ j < z.1.1, i ∈ Tile.names (names z j) := by
  unfold recipe
  rw [Flatten.mem_table]
  constructor
  · rintro ⟨j,p,k,h,rfl⟩
    exact ⟨j,Mix.consecutive_mem.mp p,mem_image.mpr ⟨k,mem_range.mpr h,rfl⟩⟩
  rintro ⟨j,h,y⟩
  obtain ⟨k,b,rfl⟩ := mem_image.mp y
  exact ⟨j,Mix.consecutive_mem.mpr h,k,mem_range.mp b,rfl⟩

end NR15.Flag.Aux.Station.Menu

