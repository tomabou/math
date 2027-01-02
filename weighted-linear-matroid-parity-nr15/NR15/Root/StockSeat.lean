import NR15.Root.StockNext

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
def slot (v : View F) (id : Plain I Y → ℕ) : Axis I Y → ℕ :=
  Sum.elim id (fun i => total v + id (.inr i))

def plainOf : Axis I Y → Plain I Y := Sum.elim _root_.id Sum.inr

theorem slot_unit : slot v id (unit Y k) = id (.inl (.inl k)) := rfl
theorem slot_tip : slot v id (tip I b i) = id (.inr ⟨i,b i⟩) := rfl
theorem slot_plug :
    slot v id (plug I b i) = total v + id (.inr ⟨i,b i⟩) := rfl

theorem plain_present (g : Slots.First rank o) (u : x ∈ stock rank o o W) :
    present W o (plainOf x) := by
  rcases x with (((k|i)|⟨i,y⟩)|⟨i,y⟩) <;> simp [Current,Later] at u
  · exact u
  · trivial
  · exact fun p : o i = y => u.ne (congrArg _ p)
  exact fun p : o i = y => u.ne (congrArg _ p)

structure Setup (M : Matrix (Plain I Y) (Plain I Y) F) (W : Finset I)
    (o : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) : Prop extends Port.Stored M W o rank γ id v where
  first : Slots.First rank o
  alt : Alt M
  grade : Graded M γ Bool.not

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.lt {u : Plain I Y} (p : present W o u) : id u < total v :=
  w.bij.mapsTo p

theorem Setup.foot (u : x ∈ stock rank o o W) : id (plainOf x) < total v :=
  w.lt (plain_present w.first u)

theorem Setup.scope : Scope (slot v id) (stock rank o o W) (2*total v+1) := by
  intro x m
  have h := w.foot m
  cases x <;> simp only [slot,plainOf,Sum.elim_inl,Sum.elim_inr,_root_.id] at h ⊢ <;> omega

theorem Setup.inj : Set.InjOn (slot v id) (stock rank o o W) := by
  intro x hx y hy e
  have p := w.foot hx
  have q := w.foot hy
  have r : plainOf x = plainOf y := by
    apply w.bij.injOn (plain_present w.first hx) (plain_present w.first hy)
    cases x <;> cases y <;>
      simp only [slot,plainOf,Sum.elim_inl,Sum.elim_inr,_root_.id] at e p q ⊢ <;> omega
  cases x <;> cases y <;>
    simp only [slot,plainOf,Sum.elim_inl,Sum.elim_inr,_root_.id,Sum.inl.injEq,Sum.inr.injEq]
      at e p q r ⊢
  · exact r
  · omega
  · omega
  exact r

theorem Setup.stock (a : ∀ i,Y i) (U : Finset I) :
    stock rank o a (W \ U) ⊆ stock rank o o W :=
  stock_mono w.first (fun i => or_iff_not_imp_left.mpr fun p => w.first i _ (Ne.symm p))
    sdiff_subset

end NR15.Root.Board
