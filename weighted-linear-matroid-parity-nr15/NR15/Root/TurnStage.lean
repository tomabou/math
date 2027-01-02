import NR15.Root.TurnOutput

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Turn
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}

open Ledger Port Vault
variable {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : View F} {s q : Stack} {l n m : ℕ} {ε : ℝ} {u : Phase.Pair F}
    {N R₀ G₀ : ℕ} {k : Ticket F} {r : ℕ → ℕ} {μ : Mem ℕ}
    {V₀ : Finset I} {H₀ : Finset J} {bill thin sum : ℕ}

variable (w : Claim (remaining M o a U) rank o a S D h (W \ U) R V e i x P)
    (d : Delivered (remaining M o a U) rank o a S (W \ U) V e i x P b Z)
    (p₀ : Phase.Progress M W U V₀ o a c rank γ id v N R₀ G₀ ε H₀ u thin sum bill)
    (z₀ : Issued rank id v o a (W \ U) e H P i x r k)
include w d p₀ z₀

omit w d p₀ z₀ in
def price (ε : ℝ) (x : Request F) := Phase.charge ε (asked x).2

theorem chargeable (s₀ : Phase.Settings N R₀ G₀ ε v H₀) (extent : k.2.1 ≤ N) :
    let t := ticket R₀ G₀ v u k
    (job F s₀.bound.slack).Runs t (receipt t)
      (price ε t + 64*N*((changes a b).card+1)) :=
  run s₀.bound.slack _ ((post w d p₀.cur z₀ p₀.toPeriod).run s₀.lim s₀.bound.slack)
    (Nat.add_le_add_left (wage_bound w d p₀.cur z₀ R₀ G₀ s₀.room extent) _)

theorem stable (q : (receipt (ticket R₀ G₀ v u k)).1.2.1 ≠ true) :
    Port.base (receipt (ticket R₀ G₀ v u k)).1.2.2.1.2 = Port.base u.1.2 :=
  (post w d p₀.cur z₀ p₀.toPeriod).same_base p₀.toSound q

theorem forward (s₀ : Phase.Settings N R₀ G₀ ε v H₀) (open_ : u.1.1.1 < G₀) :
    let t := ticket R₀ G₀ v u k
    ∃ V₁ c', Phase.Progress M W (U ∪ Z) V₁ o b c' rank γ id v N R₀ G₀ ε H₀
      (receipt t).1.2.2 (thin + Phase.thin H₀ a b) (sum + (changes a b).card)
      (bill + price ε t) :=
  p₀.next s₀ (next_record w d p₀.cur z₀) subset_union_left d.rise rfl open_


end NR15.Root.Board.Turn
