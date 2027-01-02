import NR15.Root.TaxState

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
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
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable (r : Room N Q₀ R L₀ h χ u)
include r
theorem Room.motion (t : Stroll.Motion h χ m u u₁ p₀ q₀) :
    Room N Q₀ R L₀ h χ u₁ := by
  have s := t.stride.flow.size
  have b := t.stride.flow.black
  have p := t.budget
  have q := t.ink
  have a := t.drops.plain
  have y := t.drops.ink
  obtain ⟨_,_,_,_⟩ := r
  constructor <;> omega

theorem Room.tend (t : Tend.Delivered h p χ u.S u.V u.e m u₂ u₁ p₀ q₀)
    (j : u₂.p = u.p) (k : u₂.q = u.q) (x : Cargo.mass u₂.c = Cargo.mass u.c)
    (y : Cargo.load u₂.c ≤ Cargo.load u.c) :
    Room N Q₀ R L₀ p χ u₁ := by
  have s := t.flow.size
  have b := t.flow.black
  have q := t.paid
  have u := t.ink
  have a := t.drops.plain
  have y := t.drops.ink
  obtain ⟨_,_,_,_⟩ := r
  constructor <;> omega
theorem Room.paid : u.p ≤ N*L₀ :=
  (Nat.le_add_right ..).trans r.white
theorem Room.ink : u.q ≤ R*L₀ :=
  (Nat.le_add_right ..).trans r.black
theorem Room.mass : Cargo.mass u.c ≤ N :=
  (Nat.le_add_right ..).trans r.space

end NR15.Root.Board.Tax
