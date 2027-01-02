import NR15.Root.TurnTable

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

variable (v₀ : Phase.Period M W U V₀ o a c rank γ id v u)
include v₀

theorem written (R₀ G₀ : ℕ) (y : Pipe.Places H (H ∩ V) r)
    (f : Hall.Keys V H e r μ) :
    Hall.Written P H r (Hall.echo (remaining M o a U) e (pair (pivot I o a i) x) P)
      (receipt (ticket R₀ G₀ v u k)).2.2.1 := by
  obtain ⟨q,φ,m⟩ := real_table w d l₀ z₀ v₀ R₀ G₀
  exact z₀.place.written z₀.list z₀.first (spelled w d l₀ z₀) m (Subset.refl H)
    (unique_keys w.ok z₀.first f) y

theorem signal (R₀ G₀ : ℕ) {j : ℕ → Axis I Y → F}
    (r : Hall.Moved (remaining M o a U) (pair (pivot I o a i) x) R V P e j) :
    Solved (slot v id) (remaining M o a U) (stock rank o a (W \ U)) P V j
      (receipt (ticket R₀ G₀ v u k)).2.2.2 := by
  obtain ⟨q,φ,m⟩ := real_table w d l₀ z₀ v₀ R₀ G₀
  have t := w.flush d l₀.first (l₀.trace.regular l₀.first) disjoint_sdiff_self_right l₀.alt
  exact fun _ y => (spelled w d l₀ z₀).signal m w.ok r t z₀.list q y
    (fun _ e => (l₀.real (l₀.stock a U e)).1)

omit w d l₀ z₀ v₀ in
theorem narrow {X Y : Finset ℕ} {r : ℕ → ℕ} {A B : Columns F}
    (w : Hall.Written P X r A B) (p : Y ⊆ X) : Hall.Written P Y r A B :=
  ⟨fun _ m => w.copy _ (p m),fun _ m => w.zero _ (p m),fun _ m => w.empty _ (p m)⟩

end NR15.Root.Board.Turn
