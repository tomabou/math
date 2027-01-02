import NR15.Flag.RibbonFees
import NR15.Flag.MixUid
/-! The active packet is read against arriving white axes after
the clipped physical shear. The price readings and contacts
are indexed by persistent global names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered NR15.Flag.Ordered.Pale NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}


abbrev Data (F : Type) := (Bundle.Packet × ℤ) × Mem F
def debitAt (a : Data F) (i : ℕ) :=
  if price a.1.1 i ≤ a.1.2 then a.2 (name a.1.1 i) else 0
def coefficient (a : Data F) := tab 0 (Bundle.count a.1.1) (debitAt a)
def keyed (a : Data F) :=
  scatter (Bundle.count a.1.1) (name a.1.1) (debitAt a) (fun _ => 0)
def positions (q : Bundle.Packet) := NR53.enumerate (Bundle.black q) (Bundle.count q)
def selected (q : Bundle.Packet) := Mix.applyIds (name q) (positions q)

abbrev Ticket (F : Type) := (Ids × Mem ℕ × ℕ) × Data F × Grid F
abbrev Work (F : Type) := (Ids × Mem ℕ × ℕ) × Ids × Mem F × Grid F
def align (x : Ticket F) : Work F :=
  (x.1,selected x.2.1.1.1,keyed x.2.1,x.2.2)
def contact (x : Work F) (i j : ℕ) :=
  x.2.2.1 j * x.2.2.2 (x.1.2.1 i) x.1.2.2 - x.2.2.2 (x.1.2.1 i) j
def takeRows (x : Work F) :=
  Tile.paste x.1.1 x.2.1 (contact x) (fun _ _ => 0)
def table (x : Ticket F) := takeRows (align x)

variable {a : Data F} {q : Bundle.Packet} {x : Ticket F}

theorem positions_size (q : Bundle.Packet) :
    (positions q).1 = #((range (Bundle.count q)).filter (fun i => Bundle.black q i = true)) := by
  let y := positions q
  have m := enumerate_spec (Bundle.black q) (Bundle.count q)
  have e : Mix.simple y := fun _ h _ w => m.inject _ (mem_range.mp h) _ (mem_range.mp w)
  rw [← e.card]
  congr 1
  ext i
  rw [mem_filter,mem_range]
  constructor
  · rintro h
    obtain ⟨k,t,rfl⟩ := mem_image.mp h
    exact m.valid k (mem_range.mp t)
  rintro ⟨l,g⟩
  obtain ⟨k,t,v⟩ := m.all _ l g
  exact mem_image.mpr ⟨k,mem_range.mpr t,v⟩

theorem positions_le (q : Bundle.Packet) :
    (positions q).1 ≤ Bundle.count q := by
  rw [positions_size]
  exact (card_filter_le ..).trans_eq (card_range _)

theorem selected_mem (l : i < Bundle.count q) (g : Bundle.black q i = true) :
    name q i ∈ Tile.names (selected q) := by
  obtain ⟨k,t,v⟩ := (enumerate_spec (Bundle.black q) (Bundle.count q)).all _ l g
  exact mem_image.mpr ⟨_,mem_range.mpr t,(Mix.applyIds_at t).trans (congrArg _ v)⟩

theorem keyed_at (l : i < Bundle.count a.1.1)
    (u : Set.InjOn (name a.1.1) (range (Bundle.count a.1.1))) :
    keyed a (name a.1.1 i) = debitAt a i :=
  scatter_on l fun _ g e => congrArg (debitAt a) (u (mem_range.mpr l) (mem_range.mpr g) e).symm

variable {M : Mem ℕ} {b : Ids} {G : Grid F} {pivot : ℕ}
theorem get (l : i < Bundle.count a.1.1) (g : Bundle.black a.1.1 i = true)
    (u : Set.InjOn (name a.1.1) (range (Bundle.count a.1.1))) (t : j ∈ Tile.names b) :
    table ((b,M,pivot),a,G) j (name a.1.1 i) =
      debitAt a i * G (M j) pivot - G (M j) (name a.1.1 i) := by
  rw [table,takeRows,Tile.value]
  split
  · dsimp only [align,contact]
    rw [keyed_at l u]
  next q => exact (q ⟨t,selected_mem l g⟩).elim

end NR15.Flag.Aux.Brine
