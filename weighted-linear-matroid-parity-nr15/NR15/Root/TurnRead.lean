import NR15.Root.TurnIssued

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
    (l₀ : Phase.Seen M W U o a rank γ id v u.1)
    (z₀ : Issued rank id v o a (W \ U) e H P i x r k)
include w d l₀ z₀

theorem recorded : Marked v id W o rank (next o a b Z) (trace v k).2 := by
  rw [← w.mass d]
  refine ⟨footprint w d l₀,?_⟩
  intro j m
  have p : Scope (slot v id) (stock rank o o W) (2*total v) :=
    fun _ u => (l₀.real u).1
  rw [trace,z₀.tip]
  exact marked_ok w.ok z₀.list z₀.ink l₀.inj (footprint w d l₀) p m

theorem next_record :
    Record M W (U ∪ Z) o b rank γ id v (newValue v u k) :=
  ⟨l₀.toSetup,l₀.trace.step d.available d.two ⟨d.rise,d.accepted,fun _ => w.greatest d⟩,
    l₀.toRecord.settled (recorded w d l₀ z₀)⟩

omit w d l₀ z₀ in
theorem input_eq (v : View F) (R G : ℕ) (u : Phase.Pair F) (k : Ticket F) :
    (asked (ticket R G v u k)).2 = Phase.plea R G v u (newValue v u k) := rfl

theorem post (v₀ : Phase.Period M W U V₀ o a c rank γ id v u) :
    Phase.Step M W U V₀ o a c rank γ id v u (U ∪ Z) b (newValue v u k) :=
  ⟨v₀,next_record w d l₀ z₀,subset_union_left,d.rise,rfl⟩

theorem raw_width :
    (fromTicket k).1 ≤ (changes a b).card*2+2 := by
  have q := Ledger.scale w.ok z₀.list 1
  rw [w.mass d,next_size,d.two,mul_one,mul_one] at q
  omega

theorem physical_size :
    (via v u.1.1 (newValue v u k)).1 = (changes a b).card*2+2 := by
  rw [gap_count l₀.toRecord (next_record w d l₀ z₀) subset_union_left d.rise]
  change _ + ((u.1.1.1+1)-u.1.1.1)*2 = _
  omega

theorem dimensions :
    (changes a b).card*2+2 ≤ 2*total v := by
  rw [← physical_size w d l₀ z₀]
  exact (gap_width l₀.toRecord (next_record w d l₀ z₀) subset_union_left d.rise).trans
    (Nat.mul_le_mul_left _ l₀.size)

end NR15.Root.Board.Turn
