import NR15.Root.StockSeat

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
def listBelow (n : ℕ) : Stack := (n,tab 0 n _root_.id)

theorem listed_below (n : ℕ) : Stack.Lists (listBelow n) (range n) := by
  refine ⟨?_,(card_range _).symm⟩
  rw [support,listBelow]
  simp only
  ext i
  constructor
  · intro m
    obtain ⟨j,t,rfl⟩ := mem_image.mp m
    rw [tab_in _ _ (mem_range.mp t)]
    exact t
  intro h
  exact mem_image.mpr ⟨i,h,tab_in _ _ (mem_range.mp h)⟩

theorem initial_world (g : Slots.First rank o) :
    x ∈ world rank o o W ↔ ∃ j, present W o j ∧ x = Sum.inl j := by
  rcases x with (((k|i)|⟨i,y⟩)|⟨i,y⟩) <;> simp [Current,present]
  exact ⟨fun e p => e.ne (congrArg _ p),g _ _⟩

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.address :
    (world rank o o W).image (slot v id) = range (total v) := by
  ext i
  constructor
  · intro p
    obtain ⟨x,h,rfl⟩ := mem_image.mp p
    obtain ⟨y,u,rfl⟩ := (initial_world w.first).mp h
    exact mem_range.mpr (w.lt u)
  intro p
  obtain ⟨j,u,rfl⟩ := w.bij.surjOn (mem_range.mp p)
  exact mem_image.mpr ⟨.inl j,(initial_world w.first).mpr ⟨_,u,rfl⟩,rfl⟩

theorem Setup.darkAddress :
    (Spine.dark (color γ) (world rank o o W)).image (slot v id) = range (black v) := by
  ext i
  constructor
  · intro p
    obtain ⟨x,h,rfl⟩ := mem_image.mp p
    obtain ⟨y,u,rfl⟩ := (initial_world w.first).mp (mem_filter.mp h).1
    exact mem_range.mpr ((w.color y u).mpr (mem_filter.mp h).2)
  intro p
  obtain ⟨j,u,rfl⟩ := w.bij.surjOn ((mem_range.mp p).trans_le w.size)
  exact mem_image.mpr ⟨.inl j,mem_filter.mpr ⟨(initial_world w.first).mpr ⟨_,u,rfl⟩,
    (w.color _ u).mp (mem_range.mp p)⟩,rfl⟩

theorem Setup.initial : Pointed (slot v id) (world rank o o W) (listBelow (total v)) :=
  ⟨w.inj.mono world_sub,by rw [w.address]; exact listed_below _⟩

theorem Setup.blacks :
    Pointed (slot v id) (Spine.dark (color γ) (world rank o o W)) (listBelow (black v)) :=
  ⟨w.initial.1.mono (filter_subset ..),by rw [w.darkAddress]; exact listed_below _⟩

end NR15.Root.Board
