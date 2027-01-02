import NR15.Root.StrollScope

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
open Stroll Marks
variable [DecidableEq F] {ι : Axis I Y → ℕ} {s : Stack} {v : Cargo.Desk F}
    {l : List (Axis I Y)} {R V H P : Finset ℕ}
    {m n k₀ p₀ q₀ p₁ q₁ N : ℕ}
    {u u₁ u₂ u₃ : Place (Axis I Y) F}
    {permit : ℕ → Finset (Axis I Y) → Prop}
    {d₀ : Diary F} {c' : Cargo.Canvas F} {D' : Port.Factors F} {mask : Mem Bool}

theorem Scope.march (f : March K h (priority I rank) ι χ (namesOf Y W) D N permit v u u₁ p₀ q₀)
    (w : Scope K rank o a h W u.S)
    (q : WindowAt K D ι χ v.1.2 u₁.c c' u₁.d d₀ D')
    (r : Gate.Settled (Cargo.panel c') D' mask)
    (z : ∀ j < Gate.tests u₁.d.1, Gate.denied (Cargo.panel c') D' d₀.1 j) :
    Scope K rank o a h W u₁.S := by
  induction f with
  | idle => exact w
  | more _ y t ih =>
    apply ih _ q z
    rcases y.form with b|⟨Q,x,s,l,g⟩
    · rw [←b.1];exact w
    have h := t.motion.stride
    exact w.dismiss g t.start (q.of_stride h) r (fun j m => z j (m.trans_le h.past.tests))

end NR15.Root.Board
