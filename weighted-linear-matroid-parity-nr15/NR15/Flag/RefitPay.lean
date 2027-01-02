import NR15.Flag.RefitSweep
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

open NR15.Spur

open NR53.Wedge.Spin.Fold NR53.Branched.Rescan.Period
variable {φ : Fin n → Fin n} {u : Map F} {Q R : ℕ} {Q₀ R₀ : ι → ℕ}

def amount (δ : ℝ) (N H M Q : ℕ) := price δ N H M + Hull.price δ N H Q

theorem Valid.cost (u : 0 ≤ δ) (a : Valid n N H M r κ D p₀ q m)
    (h : Match.Valid n N H R Q r κ D p₀ m) :
    price δ N H M ≤ amount δ N H M Q ∧ Hull.price δ N H Q ≤ amount δ N H M Q := by
  refine ⟨le_add_of_nonneg_right (zero_le_one.trans ((h.permit.budget u).trans
    (h.permit.whole u))),le_add_of_nonneg_left ?_⟩
  exact add_nonneg (zero_le_one.trans (setup_one ..)) (zero_le_one.trans (a.bounds.costly u).1)

theorem paid_before (u : 0 < δ)
    (a : ∀ i, Valid (n₀ i) (N₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i) (p₁ i) (q₀ i) (m₀ i))
    (h : ∀ i, Match.Valid (n₀ i) (N₀ i) (H₀ i) (R₀ i) (Q₀ i) (r₀ i) (a₀ i)
      (D₀ i) (p₁ i) (m₀ i)) (V : ι → Grid F) :
    Paid F (fun i => request (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) true (V i))
      (fun i => before (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) (V i))
      (fun i => amount δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)) := by
  let B := fun i => amount δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)
  let X := fun i => request (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) true (V i)
  have x := Paid.input (F:=F) (a:=X) (T:=B)
  have y := x.snd.snd
  have g := (((x.fst.fst.pair x.fst.snd.fst).pair x.snd.fst).pair
    ((y.fst.pair y.snd.fst.snd).pair y.snd.snd)).seq
      ((Match.paid_guided u h (fun _ => true) V).mono (fun i => ((a i).cost u.le (h i)).2))
  exact (x.fst.pair (x.snd.fst.pair (y.fst.pair (y.snd.fst.pair
    (y.snd.snd.fst.pair g))))).seq
    ((paid u a (fun _ => true) _).mono (fun i => ((a i).cost u.le (h i)).1))

theorem paid_after (u : 0 < δ)
    (a : ∀ i, Valid (n₀ i) (N₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i) (p₁ i) (q₀ i) (m₀ i))
    (h : ∀ i, Match.Valid (n₀ i) (N₀ i) (H₀ i) (R₀ i) (Q₀ i) (r₀ i) (a₀ i)
      (D₀ i) (p₁ i) (m₀ i)) (V : ι → Grid F) :
    Paid F (fun i => request (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) false (V i))
      (fun i => after (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) (V i))
      (fun i => amount δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)) := by
  let B := fun i => amount δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)
  let X := fun i => request (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) false (V i)
  have x := Paid.input (F:=F) (a:=X) (T:=B)
  have y := x.snd.snd
  have g := (paid u a (fun _ => false) V).mono (fun i => ((a i).cost u.le (h i)).1)
  exact (((x.fst.fst.pair x.fst.snd.fst).pair x.snd.fst).pair
    ((y.fst.pair y.snd.fst.snd).pair (y.snd.snd.fst.pair g))).seq
    ((Match.paid_guided u h (fun _ => false) _).mono (fun i => ((a i).cost u.le (h i)).2))

end NR15.Flag.Refit
