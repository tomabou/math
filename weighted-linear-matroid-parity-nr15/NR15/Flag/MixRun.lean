import NR15.Flag.MixTrace
import NR15.Flag.MixPaid
/-! A complete one-sided replay and the two-sided public
contact update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open Lace

abbrev Deck (F : Type) :=
  (Shelf × Sluice.Run F × ℕ × Bool) × ℕ × Recipe F × Recipe F
abbrev Trial (F : Type) := ((Deck F × Shelf) × Shelf) × Grid F

def call (z : Trial F) (c : Bool) : Source F :=
  let d := z.1.1.1
  ((((get d.1.1 c,get z.1.1.2 (!c)),d.1.2,z.2),c,d.2.1),
   if c then d.2.2.2 else d.2.2.1)

def plates (z : Trial F) (c : Bool) := finalGrid (call z c)
def move (z : Trial F) := face z.1.1.2 z.1.2 z.2 (plates z)

abbrev Ticket (F : Type) := ((Deck F × Shelf × Shelf) × Shelf × Shelf) × Grid F
def forward (z : Ticket F) : Trial F :=
  (((z.1.1.1,z.1.1.2.1),z.1.2.2),z.2)
def first (z : Ticket F) := move (forward z)
def rear (z : Ticket F) : Trial F :=
  (((z.1.1.1,z.1.1.2.2),z.1.2.2),transcribe z.1.1.2.2 z.1.2.1 (first z) z.2)
def twice (z : Ticket F) :=
  transcribe z.1.2.2 z.1.1.2.2 (move (rear z)) (first z)

def internal (δ : ℝ) (x : Source F) (T : ℝ) :=
  (∃ d o n r u a b v, Crossing.Bill x.1 d o δ n r u a b v T) ∧
  (Sluice.cols x.1.1).1*(x.2.1.1:ℝ) ≤ T
def priced (δ : ℝ) (z : Trial F) (T : ℝ) :=
  ∀ c, internal δ (call z c) T ∧ (area z.1.1.2 z.1.2 c : ℝ) ≤ T
def publicCost (δ : ℝ) (z : Ticket F) (T : ℝ) :=
  priced δ (forward z) T ∧ priced δ (rear z) T ∧
  ∀ c, (area z.1.1.2.2 z.1.2.1 c : ℝ) ≤ T

variable {z : ι → Trial F} {τ : ι → Ticket F}
    (pos : 0 < δ)
    (q : ∀ i, priced δ (z i) (T i))
    (f : ∀ i, publicCost δ (τ i) (T i))

theorem priced.budget {s : Trial F} {t : ℝ} (g : priced δ s t) : 1 ≤ t := by
  obtain ⟨_,_,_,_,_,_,_,_,y⟩ := (g false).1.1
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans y.adequate

theorem call_fixed (c : Bool) : Fixed F (fun t : Trial F => call t c) := by
  cases c <;> circuit

include pos q in
theorem plates_paid (c : Bool) : Paid F z (fun i => plates (z i) c) T := by
  choose d o n r u a b v p using fun i => (q i c).1.1
  exact ((call_fixed c).paid z (fun i => (q i).budget)).seq
    (Lace.priced (X:=fun i => call (z i) c) p pos (fun i => (q i c).1.2))

include pos q in
theorem move_paid : Paid F z (move ∘ z) T := by
  have h : Budget T := fun i => (q i).budget
  have p := (Fixed.var (X:=Trial F) (F:=F)).paid z h
  exact ((p.fst.fst.snd.pair p.fst.snd).pair
    (((plates_paid pos q false).pair (plates_paid pos q true)).pair p.snd)).seq
    (paid_paint h (fun i c => (q i c).2))

end NR15.Flag.Aux.Mix
