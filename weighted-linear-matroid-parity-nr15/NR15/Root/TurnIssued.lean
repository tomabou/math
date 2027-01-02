import NR15.Root.TurnJob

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

def ticket (R₀ G₀ : ℕ) (v : View F) (u : Phase.Pair F) (k : Ticket F) : Request F :=
  (((R₀,G₀),v,u),k)

structure Issued (rank : ∀ i,Y i → ℕ) (id : Plain I Y → ℕ) (v : View F)
    (o a : ∀ i,Y i) (W : Finset I) (e : ℕ → Hall.Role (Axis I Y) F)
    (H P : Finset ℕ) (i : J) (x : Axis I Y) (r : ℕ → ℕ) (k : Ticket F) : Prop where
  first : P ⊆ H
  fresh : Gate.Entries (Pipe.plus r P) k.1.2
  ordinary : Formal H r k.1.1.2.1
  place : Physical (slot v id) (stock rank o a W) e H r k.1.1.2.2 k.2.1
  ink : ∀ j ∈ P, Patch (slot v id) (Hall.chosen e j) (Hall.weight e j) (k.1.1.1 j) (2*total v)
  tip : k.2.2 = (slot v id ((pair (pivot I o a i) x) true),
    slot v id ((pair (pivot I o a i) x) false))

def fromTicket (k : Ticket F) := chosenRows k.1.2 k.1.1.2.1
def trace (v : View F) (k : Ticket F) :=
  sign ((2*total v,fromTicket k,k.1.1.1),k.2.2)
def newValue (v : View F) (u : Phase.Pair F) (k : Ticket F) :=
  settle v u.1.1 (trace v k).2


variable (w : Claim (remaining M o a U) rank o a S D h (W \ U) R V e i x P)
    (d : Delivered (remaining M o a U) rank o a S (W \ U) V e i x P b Z)
    (l₀ : Phase.Seen M W U o a rank γ id v u.1)
    (z₀ : Issued rank id v o a (W \ U) e H P i x r k)
include w d l₀ z₀

omit w d l₀ in
theorem Issued.list : Stack.Lists (fromTicket k) P :=
  Ledger.available z₀.fresh z₀.first z₀.ordinary

omit z₀ in
theorem footprint :
    Hall.mass e (pair (pivot I o a i) x) P ⊆ stock rank o o W := by
  rw [w.mass d]
  exact (in_next d.rise d.available).trans (world_sub.trans (l₀.stock a U))

theorem spelled :
    Shows (slot v id) P (Hall.chosen e) (Hall.mass e (pair (pivot I o a i) x) P)
      (Hall.weight e) (trace v k).1 :=
  posted_valid w.ok z₀.list z₀.ink l₀.inj (footprint w d l₀)

end NR15.Root.Board.Turn
