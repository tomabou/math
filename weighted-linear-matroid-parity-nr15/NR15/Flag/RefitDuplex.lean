import NR15.Flag.RefitExchange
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


open NR53.Repair.Actual.Middle.Veil.Prefixes
variable {κ' : Replace.Packet F} {D' : Postorder.Split.Table} {p' : Mem ℕ}


variable {u₀ : ι → Map F} {s₀ s₁ : ι → Top F}

abbrev Duplex (F : Type) := (ℕ × ℕ × ℕ) × Mem Bool × (Top F × Top F) × Mem ℕ × Map F × Grid F

def send (n H M : ℕ) (r : Mem Bool) (a a' : Top F) (q : Mem ℕ) (u : Map F) (V : Grid F) : Duplex F :=
  ((n,H,M),r,(a,a'),q,u,V)

def Fit (n N H M : ℕ) (r : Mem Bool) (a a' : Top F) (q : Mem ℕ) :=
  Valid n N H M r a.1 a.2.1 a.2.2 q blank ∧ Valid n N H M r a'.1 a'.2.1 a'.2.2 q blank

theorem Fit.charge (g : 0 ≤ δ) {a a' : Top F} (x : Fit n N H M r a a' q) (V : Grid F) :
    Reduce.Peel.area (n,r,V) ≤ price δ N H M := by
  have y := x.1.bounds.costly g
  obtain ⟨_,_,_,v⟩ := x.1
  exact (mix_cost v.rank v.room.cols V).trans
    (le_add_of_nonneg_right (zero_le_one.trans y.1))

set_option maxHeartbeats 750000 in
theorem paid_exchange (v : 0 < δ)
    (w : ∀ i, Fit (n₀ i) (N₀ i) (H₀ i) (M₀ i) (r₀ i) (s₀ i) (s₁ i) (q₀ i))
    (u₀ : ι → Map F) (V₀ : ι → Grid F) :
    Paid F (fun i => send (n₀ i) (H₀ i) (M₀ i) (r₀ i) (s₀ i) (s₁ i) (q₀ i) (u₀ i) (V₀ i))
      (fun i => exchange (n₀ i) (H₀ i) (M₀ i) (r₀ i) (s₀ i) (s₁ i) (q₀ i) (u₀ i) (V₀ i))
      (fun i => price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let B := fun i => price δ (N₀ i) (H₀ i) (M₀ i)
  let X := fun i => send (n₀ i) (H₀ i) (M₀ i) (r₀ i) (s₀ i) (s₁ i) (q₀ i) (u₀ i) (V₀ i)
  have budget : Budget B := fun i => (setup_one ..).trans
    (le_add_of_nonneg_right (zero_le_one.trans ((w i).1.bounds.costly v.le).1))
  have x := Paid.input (F:=F) (a:=X) (T:=B)
  have y := x.snd.snd
  have b := y.snd.fst.pair (x.thenFixed
    (show Fixed F (fun _ : Duplex F => blank) by circuit) budget)
  have j := x.thenFixed (show Fixed F (fun _ : Duplex F => true) by circuit) budget
  have z := x.thenFixed (show Fixed F (fun _ : Duplex F => false) by circuit) budget
  have s := (x.fst.pair (x.snd.fst.pair (y.fst.fst.pair (b.pair
    (j.pair y.snd.snd.snd))))).seq (paid v (fun i => (w i).1) (fun _ => true) V₀)
  have g := ((x.fst.fst.pair x.snd.fst).pair (y.snd.snd.fst.pair s)).seq
    ((paid_multiply _).mono (fun i => (w i).charge v.le _))
  exact (x.fst.pair (x.snd.fst.pair (y.fst.snd.pair (b.pair
    (z.pair g))))).seq (paid v (fun i => (w i).2) (fun _ => false) _)

end NR15.Flag.Refit
