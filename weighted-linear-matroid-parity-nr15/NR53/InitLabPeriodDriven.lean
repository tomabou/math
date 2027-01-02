import NR53.InitLabPeriodCarried
import NR53.InitLabPeriodMileage
import NR53.RefillData

/-! The total distance accumulated by a refill is the length above the former height of the inspected axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Wedge.Spin.Fold
variable {e : Fin n ↪ Fin m} {γ₀ : Fin m → Bool} {L₀ : Set (Fin m)}
  {j₀ : Fin m} {lit : Mem Bool} {κ : Replace.Packet F}
  {xs : List (Slip F (Fin m))} {b₀ : Slip F (Fin m)}
namespace Bound

def driven (x : Refill.File F) (i : Fin n) (k o : ℕ) :=
  above (x.pile n o i) (x.pile n k i).2.1

theorem pushed (w : Selected x n o i) :
    (x.pile n (o+1) i).2.1 = (x.pile n o i).2.1+1 ∧
    (x.pile n (o+1) i).1 = (x.flags o).2.2.2.1.toNat ∧
    Pile.Same (x.pile n o i) (Pile.pop (x.pile n (o+1) i)) := by
  change (x.flags o).2.2.2.2 i.val = true at w
  change (x.write i.val o (x.cell i.val o)).2.2.2.1 = _ ∧
    (x.write i.val o (x.cell i.val o)).2.2.1 = _ ∧
    Pile.Same _ (Pile.pop (x.write i.val o (x.cell i.val o)).2.2)
  simp only [File.write,w,↓reduceIte]
  exact ⟨rfl,rfl,Pile.previous ..⟩

theorem growing (x : Refill.File F) (i : Fin n) (v : k ≤ o) :
    (x.pile n k i).2.1 ≤ (x.pile n o i).2.1 := by
  induction o,v using Nat.le_induction with
  | base => exact le_rfl
  | succ o _ ih =>
    by_cases a : Selected x n o i
    · rw [(pushed a).1];omega
    unfold File.pile
    rw [skipped a]
    exact ih

theorem driven_write (v : k ≤ o) (w : Selected x n o i) :
    driven x i k (o+1) = (x.flags o).2.2.2.1.toNat + driven x i k o := by
  obtain ⟨g,t,a⟩ := pushed w
  unfold driven
  rw [travel_path a (by rw [g];exact Nat.lt_succ_of_le (growing x i v)),t]

theorem driven_skip (u : ¬Selected x n o i) :
    driven x i k (o+1) = driven x i k o := by
  unfold driven File.pile
  rw [skipped u]

theorem driven_start (x : Refill.File F) (i : Fin n) (o : ℕ) :
    driven x i 0 o = pathLength (x.pile n o i) (x.pile n o i).2.1 := by
  rw [driven,above,show (x.pile n 0 i).2.1 = 0 from rfl,Nat.sub_zero]

theorem driven_self (x : Refill.File F) (i : Fin n) (o : ℕ) :
    driven x i o o = 0 := by rw [driven,above,Nat.sub_self,path_zero]

theorem driven_end (v : k < o) (w : Selected x n k i) :
    driven x i k o = through (x.pile n o i) (x.pile n (k+1) i).2.1 := by
  have h₀ := growing x i (k:=k+1) v
  rw [driven,above,through]
  congr 1
  have := (pushed w).1
  omega

end Bound

end NR53.Branched.Rescan.Period
