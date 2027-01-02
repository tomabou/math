import NR15.Root.StockClear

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
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

def Display (M : Matrix (Plain I Y) (Plain I Y) F) (W U : Finset I)
    (o a : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (id : Plain I Y → ℕ)
    (v : View F) (D : Factors F) :=
  Visible D (slot v id) (remaining M o a U) (stock rank o a (W \ U))

structure Record (M : Matrix (Plain I Y) (Plain I Y) F) (W U : Finset I)
    (o a : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (y : Answer) : Prop extends Setup M W o rank γ id v where
  trace : Journey M rank o W U a y.1
  current : Returns id o a W (W \ U) y.1 y

variable (r₀ : Record M W U o a rank γ id v y₀)
include r₀

theorem Record.active : Pointed (slot v id) (world rank o a (W \ U)) (roster v y₀) :=
  r₀.roster r₀.current

theorem Record.dark : Pointed (slot v id) (Spine.dark (color γ) (world rank o a (W \ U))) (lot v y₀) :=
  r₀.active.picked fun _ h => r₀.pigment _ (r₀.stock a U (world_sub h))

theorem Record.lot_le : (lot v y₀).1 ≤ (roster v y₀).1 := by
  rw [r₀.dark.size,r₀.active.size]
  exact card_le_card (filter_subset ..)

theorem Record.limit : (lot v y₀).1 ≤ black v := r₀.dark.size.le.trans (r₀.world_width r₀.trace)

theorem Record.room : (roster v y₀).1 ≤ 2*total v :=
  pointed_fits r₀.active (fun _ m => (r₀.real (r₀.stock a U (world_sub m))).1)

theorem Record.graded : Graded (remaining M o a U) (color γ) Bool.not :=
  residual_grade (Board.graded r₀.grade) (fun q => Bool.not_not q) (r₀.trace.regular r₀.first)

theorem Record.form : Alt (remaining M o a U) :=
  residual_alt (alternating r₀.alt) (r₀.trace.regular r₀.first)

theorem Record.clear (d : Display M W U o a rank id v D₀) :
    Display M W U o a rank id v (clearGrid v D₀ y₀) :=
  r₀.patch_visible (Visible.release d r₀.dark r₀.active (filter_subset ..) world_sub
    (dark_cover r₀.graded _) r₀.form) (release_clear r₀.dark r₀.active (filter_subset ..))

theorem Record.prepare (d : Display M W U o a rank id v D₀) (x : Pointed (slot v id) S s)
    (r : Realm rank o a S h) (p : NoCycle (remaining M o a U) rank o a) :
    Fieldwork.Prepared (remaining M o a U) h S (slot v id) (color γ)
      (seed D₀ s (pigment v) (mapTo v y₀)) :=
  Visible.prepared d x ((realm_world r).trans world_sub) (r.yard r₀.form p)
    (r₀.named r₀.current r)
    (fun _ u => r₀.pigment _ (r₀.stock a U (world_sub (realm_world r u)))) r₀.graded

end NR15.Root.Board
