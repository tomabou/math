import NR53.TieLabMidReceiptRelay
import NR53.TieLabObserveDepth

/-! Reader effort after both directions of the walk. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}
variable {k u M₀ : ℕ}
open Phys.Reader

theorem Books.depth_total (w : Books z (currentPin n z') (piles n z'))
    (u : (Repair.printed z).1.1 = n) (v : (Repair.printed z').1.1 = n) :
    Roll.depth (Roll.layer z') ≤ Roll.depth (Roll.layer z) := by
  change totalN (Repair.printed z').1.1 (fun i => (z'.2 i).2.1) ≤
    totalN (Repair.printed z).1.1 (fun i => (z.2 i).2.1)
  rw [v,u]
  exact sum_le_sum (fun i _ => w.depth i)

theorem Measured.reads (b : Measured n k z) (v : (Repair.printed z).1.1 = n)
    (g : runsReady (deposit z)) :
    tickets (deposit z) ≤ (11+8*k)*n*logFactor (Roll.depth (Roll.layer z)) := by
  rw [ticket_value g]
  change Collect.Rapid.units (Repair.printed z).1.1 (Roll.layer z) ≤ _
  rw [v]
  refine (min_le_right _ _).trans (Nat.mul_le_mul_right _ ?_)
  refine (Collect.funds_runs _ _).trans (le_trans (Nat.add_le_add_right b.runs _) ?_)
  exact le_of_eq (by ring)

theorem Measured.total (b : Measured n k z) (v : (Repair.printed z).1.1 = n) :
    Roll.depth (Roll.layer z) ≤ n*(10*n + k*((n+1)*n+n)) := by
  change totalN (Repair.printed z).1.1 (fun i => (z.2 i).2.1) ≤ _
  rw [v]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using!
    (sum_le_sum (s:=univ) (fun (i : Fin n) _ => b.depth i))

/-! Total pile depth is polynomial even for very large prices. -/
theorem powers_four (l : 13*(n+1) ≤ M₀) (h : k ≤ 16*M₀) :
    n*(10*n + k*((n+1)*n+n)) + 2 ≤ (M₀+2)^4 := by
  have v : 4*n ≤ M₀ := by omega
  have w : 16*n^2 ≤ M₀^2 := by nlinarith [Nat.pow_le_pow_left v 2]
  calc
    _ ≤ n*(10*n + 16*M₀*((n+1)*n+n))+2 := by gcongr
    _ = 10*n^2 + 16*n^2*(M₀*(n+2))+2 := by ring
    _ ≤ 10*M₀^2 + M₀^2*(M₀*(M₀+2))+2 := by
      have x : n ≤ M₀ := by omega
      gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M₀^3), Nat.zero_le (M₀^2)]

theorem Measured.depth_cost (b : Measured n k z) (v : (Repair.printed z).1.1 = n)
    (l : 13*(n+1) ≤ M₀) (h : k ≤ 16*M₀) :
    logFactor (Roll.depth (Roll.layer z)) ≤ 8*logFactor M₀ :=
  Observed.log_bound ((Nat.add_le_add_right (b.total v) 2).trans (powers_four l h))

/-! The restored forest needs at most a quadratic factor in extra tickets. -/
theorem Measured.ticket_cost (b : Measured n (2*(8*u^2)) z)
    (v : (Repair.printed z).1.1 = n) (g : runsReady (deposit z))
    (l : 13*(n+1) ≤ M₀) (h : u^12 ≤ M₀) (o : 0 < u) :
    tickets (deposit z) ≤ 152*u^2*M₀*logFactor M₀ := by
  have g₀ := b.reads v g
  have w : 2*(8*u^2) ≤ 16*M₀ := by
    have t : u^2 ≤ M₀ := (Nat.pow_le_pow_right o (by decide : (2:ℕ) ≤ 12)).trans h
    omega
  have a : (11+8*(2*(8*u^2)))*8 ≤ 152*u^2*13 := by
    have t : 0 < u^2 := by positivity
    omega
  refine g₀.trans ((Nat.mul_le_mul_left _ (b.depth_cost v l w)).trans ?_)
  calc
    _ = (11+8*(2*(8*u^2)))*8*n*logFactor M₀ := by ring
    _ ≤ 152*u^2*13*n*logFactor M₀ := by gcongr
    _ = 152*u^2*(13*n)*logFactor M₀ := by ring
    _ ≤ _ := by gcongr;omega

end NR53.Repair.Actual.Middle
