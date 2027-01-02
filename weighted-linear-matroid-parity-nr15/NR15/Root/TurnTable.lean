import NR15.Root.TurnRead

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

theorem real_table (v₀ : Phase.Period M W U V₀ o a c rank γ id v u) (R₀ G₀ : ℕ) :
    let s := (formed (ticket R₀ G₀ v u k)).2.1
    let L := Hall.mass e (pair (pivot I o a i) x) P
    Pointed (slot v id) L s.1 ∧
      ∃ φ, Represents (slot v id) (remaining M o a U) (stock rank o a (W \ U)) L s.1 φ s.2 := by
  intro s L
  have q : (U ∪ Z) \ U = Z := by
    ext j
    have t : j ∈ Z → j ∉ U := fun m => (mem_sdiff.mp (d.available m)).2
    simp only [mem_sdiff,mem_union]
    tauto
  unfold L
  rw [w.mass d,← q]
  exact (post w d l₀ z₀ v₀).projection R₀ G₀

omit w d l₀ z₀ in
def labor (m s p q n : ℕ) :=
  s+1+(p+1)*(2*m+1)+1+(m+1)+(n*(q+p+1)+1)+((q+p+1)*(q+1)+2*m*(q+1)+1)

omit w d l₀ z₀ in
theorem labor_bound {s p q : ℕ} (h : s ≤ 2*p) (u : p ≤ q) (t : q ≤ 2*m)
    (c : 2*m+1 ≤ N) (g : n ≤ N) : labor m s p q n ≤ 16*N*(q+1) := by
  have z := Nat.mul_le_mul (Nat.add_le_add_right u 1) c
  have y := Nat.mul_le_mul g (show q+p+1 ≤ 2*(q+1) by omega)
  have b := Nat.mul_le_mul_right (q+1) (show q+p+1 ≤ 2*N by omega)
  have a := Nat.mul_le_mul_right (q+1) (show 2*m ≤ N by omega)
  unfold labor
  nlinarith

theorem wage_bound (R₀ G₀ : ℕ) (c : 2*total v+1 ≤ N) (g : k.2.1 ≤ N) :
    wage (ticket R₀ G₀ v u k) ≤ 64*N*((changes a b).card+1) := by
  change labor (total v) k.1.2.1 (fromTicket k).1
    (via v u.1.1 (newValue v u k)).1 k.2.1 ≤ _
  rw [physical_size w d l₀ z₀]
  refine (labor_bound (time_cut z₀.fresh z₀.list) (raw_width w d l₀ z₀)
    (dimensions w d l₀ z₀) c g).trans ?_
  nlinarith

end NR15.Root.Board.Turn
