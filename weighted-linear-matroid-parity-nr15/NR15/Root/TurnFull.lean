import NR15.Root.CarrierBound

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


variable {L i₀ j₁ : ℕ} {y : Carrier.Notes F}

omit w d p₀ z₀ in
def full (N : ℕ) (ε : ℝ) (x : Request F) := Phase.fullCharge N ε (asked x).2

theorem onward (s₀ : Phase.Settings N R₀ G₀ ε v H₀) (open_ : u.1.1.1 < G₀) :
    let t := ticket R₀ G₀ v u k
    ∃ V₁ c', Phase.Progress M W (U ∪ Z) V₁ o b c' rank γ id v N R₀ G₀ ε H₀
      (receipt t).1.2.2 (thin + Phase.thin H₀ a b) (sum + (changes a b).card)
      (bill + full N ε t) :=
  p₀.next_full s₀ (next_record w d p₀.cur z₀) subset_union_left d.rise rfl open_

theorem extra :
    let t := ticket R₀ G₀ v u k
    N*(Port.width u.1.2+(changes a b).card*2+2+1) +
      N*(Port.width (receipt t).1.2.2.1.2+1) +
      (if (receipt t).1.2.1 then N*R₀ else 0) ≤ 2*full N ε t := by
  have c := post w d p₀.cur z₀ p₀.toPeriod
  have h := c.full_min N R₀ G₀ ε
  rw [c.size_now,← Nat.add_assoc (Port.width _) _ 2] at h
  exact h

theorem billed (s₀ : Phase.Settings N R₀ G₀ ε v H₀) (extent : k.2.1 ≤ N) :
    let t := ticket R₀ G₀ v u k
    (job F s₀.bound.slack).Runs t (receipt t) (129*full N ε t) := by
  intro t
  refine Job.mono _ (chargeable w d p₀ z₀ s₀ extent) ?_
  have c : price ε t ≤ full N ε t := le_max_left _ _
  have x := extra w d p₀ z₀
  dsimp only at x
  have m := Nat.mul_le_mul_left N (show (changes a b).card+1 ≤ Port.width u.1.2 +
    (changes a b).card*2+2+1 by omega)
  rw [mul_assoc 64]
  change price ε t + _ ≤ 129*full N ε t
  change _ ≤ 2*full N ε t at x
  omega

end NR15.Root.Board.Turn
