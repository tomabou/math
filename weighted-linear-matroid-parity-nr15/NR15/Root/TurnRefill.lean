import NR15.Root.TurnFull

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


variable {L i₀ j₁ : ℕ} {bk : Carrier.Notes F}


variable (seed : Admissible rank o a (W \ U) id γ v u.1.1 u.1.2)
    (book : Filed rank o a (W \ U) id γ v bk u.1.2 N l i₀ j₁)
include seed book

omit w d p₀ z₀ seed book in
def flush (F : Type) [Field F] [DecidableEq F] :
    Job F (View F × Receipt F × Carrier.Notes F) (Carrier.Notes F) :=
  ((Job.fast _ _ quick_lot).along (fun x => (x.1,x.2.1.1.2.2.1.1)) (by circuit)).seq <|
    (Job.step (fun x => Carrier.refill (capacity x.1.1) x.2 x.1.2.1.1.2.1 x.1.2.1.1.2.2.1.2
      x.1.2.2) (by circuit)).seq (Carrier.fill F)

omit book in
theorem permitted :
    let z := (receipt (ticket R₀ G₀ v u k)).1
    Admissible rank o b (W \ (U ∪ Z)) id γ v z.2.2.1.1 z.2.2.1.2 :=
  (post w d p₀.cur z₀ p₀.toPeriod).admissible p₀.toSound seed

theorem flushed (s₀ : Phase.Settings N R₀ G₀ ε v H₀) (le₁ : i₀ ≤ N*L) (le₂ : j₁ ≤ R₀*L) :
    let t := ticket R₀ G₀ v u k
    let z := receipt t
    ∃ y', (flush F).Runs (v,z,bk) y' (Carrier.markup L (TF.scale N) * (2*full N ε t)) ∧
      y'.1 = bk.1 ∧ Filed rank o b (W \ (U ∪ Z)) id γ v y' z.1.2.2.1.2 N l i₀ j₁ := by
  intro t z
  obtain ⟨y',r,y₀,v₀⟩ := (post w d p₀.cur z₀ p₀.toPeriod).refill p₀.toSound seed book
  have a₀ : (lot v z.1.2.2.1.1).1+1 ≤ R₀ := by
    have h := s₀.lim.rows
    have t₀ : (lot v z.1.2.2.1.1).1 ≤ Port.black v := (next_record w d p₀.cur z₀).limit
    omega
  have high : N*(Port.width z.1.2.2.1.2+1) +
      (if z.1.2.1 then N*R₀ else 0) ≤ 2*full N ε t := by
    have h := extra w d p₀ z₀
    dsimp only at h
    rw [add_assoc] at h
    exact (Nat.le_add_left _ _).trans h
  have m := Carrier.fee_bound (doA:=z.1.2.1) (Z:=TF.scale N) (t:=Port.width z.1.2.2.1.2)
    le₁ le₂ s₀.room a₀ (by have := s₀.room; omega)
  have cost := m.trans (Nat.mul_le_mul_left _ high)
  have c : 2*total v+1 ≤ _ := le_trans (show 2*total v+1 ≤
      Carrier.fee (2*total v+1) (Port.width z.1.2.2.1.2) (lot v z.1.2.2.1.1)
        z.1.2.1 (TF.scale N) i₀ j₁ by
          unfold Carrier.fee
          have q := Nat.mul_le_mul_right (2*total v+1+1) (Nat.le_add_left 1 (Port.width z.1.2.2.1.2))
          rw [one_mul] at q
          omega) cost
  exact ⟨y',⟨((v,z,bk),lot v z.1.2.2.1.1),⟨rfl,rfl,c⟩,_,⟨rfl,by omega⟩,
    Job.mono _ r cost⟩,y₀,v₀⟩


end NR15.Root.Board.Turn
