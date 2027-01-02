import NR15.Root.FareMarkup

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

variable (e' : Band.Setup N Q G H z' η' ε) (inc : η ≤ η')
local notation "λ₁" => ratio Q H ε η η'
local notation "a₁" => level N Q G H ε η
local notation "a₂" => level N Q G H ε η'
local notation "v" => kit N Q G H

variable {g₀ : Cargo.Desk F} {a' : Cache F} {c' : Gate.Board}
local notation "cost" => Haul.cost v p q
local notation "request" => (1+8*cost)
local notation "charge" => budget N Q G H ε η 1 request P.card
local notation "bird" => Band.rate Q H ε η
local notation "X" => allot Q H ε η

def ticket (N Q G H m : ℕ) (ε η : ℝ) (p q i : ℕ) :=
  markup N Q G H m * budget N Q G H ε η 1 (1+8*Haul.cost (kit N Q G H) p q) i
include e
theorem expand_ticket (f : Band.Setup N Q G H z' η' ε) :
    ticket N Q G H m ε η' p q i = λ₁ * ticket N Q G H m ε η p q i := by
  unfold ticket
  rw [budget_expand e f,mul_left_comm]
theorem extra (d : m ≤ N) :
    (Cargo.tariff m X p q:ℝ) ≤ ticket N Q G H m ε η p q 0 := by
  have t : Cargo.tariff m X p q ≤ Stroll.work m X p q :=
    Nat.le_mul_of_pos_left _ (by decide)
  have u : TF.scale m ≤ markup N Q G H m :=
    le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
  apply (Nat.cast_le.mpr t).trans
  exact (work (i:=0) e d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u)
    (e.budget_pos ..))
omit e in
theorem uplift (x k y l u w : ℝ) (b : x + k ≤ y + l) (r : 1 ≤ w)
    (c : 0 ≤ x) (a : u = w*l) : x + w*k ≤ w*y + u := by
  have t := mul_le_mul_of_nonneg_left b (zero_le_one.trans r)
  linarith only [a,t,le_mul_of_one_le_left c r]
include inc e'
theorem scan (f : Fits Q z g₀.1.1.1) (d : g₀.1.2 ≤ N)
    (y : (n:ℝ) + escrow v a₁ a' j ≤ potential v a₁ c D a +
      (Haul.rounds v +1:ℝ)*Haul.amount v a₁ g₀ X p q P + 1) :
    (n:ℝ) + escrow v a₂ a' j ≤ potential v a₂ c D a +
      ticket N Q G H g₀.1.2 ε η' p q P.card := by
  rw [escrow_expand e e',balance_expand e e']
  rw [add_assoc] at y
  exact uplift _ _ _ _ _ _ (y.trans (add_le_add le_rfl (bound_amount e f d)))
    (Fare.lift e inc) (Nat.cast_nonneg _) (expand_ticket e e')

variable {p' q' W₀ : ℕ} {u : ℝ}
theorem change (f : Fits Q z D) (g : Fits Q z D') (d : m ≤ N) (w : W₀ ≤ N)
    (t : 0 ≤ u)
    (y : u + potential v a₁ c D' a' ≤ escrow v a₁ a j +
      Gate.Track.succeeding v a₁ D D' P request) :
    (↑(⌈u⌉₊ + (2*N+1) + (W₀+1+Cargo.tariff m X p' q'):ℕ):ℝ) +
        potential v a₂ c D' a' ≤
      escrow v a₂ a j + ticket N Q G H m ε η' p q P.card +
      ticket N Q G H m ε η' p' q' 0 := by
  have b := bound_update (p:=p) (q:=q) (P:=P) e f g m
  have a₀ := extra (p:=p') (q:=q') e d
  have x : (↑(⌈u⌉₊ + (2*N+1) + (W₀+1+Cargo.tariff m X p' q'):ℕ):ℝ) +
      potential v a₁ c D' a' ≤ escrow v a₁ a j +
      (ticket N Q G H m ε η p q P.card + ticket N Q G H m ε η p' q' 0) := by
    have h : (W₀:ℝ) ≤ N := by exact_mod_cast w
    unfold ticket at a₀ ⊢
    push_cast
    linarith only [b,y,a₀,h,Nat.ceil_lt_add_one t]
  rw [escrow_expand e e',balance_expand e e',add_assoc (λ₁ * escrow v a₁ a j)]
  refine uplift _ _ _ _ _ _ x (Fare.lift e inc) (by positivity) ?_
  rw [expand_ticket e e',expand_ticket (m:=m) (p:=p') (q:=q') (i:=0) e e',mul_add]

end NR15.Root.Fare
