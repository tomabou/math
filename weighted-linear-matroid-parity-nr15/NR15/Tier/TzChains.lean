import NR15.Tier.TzOnward
import NR15.Tier.SrTrip
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}


open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {file : Refill.File F} {vs : Fast.Ranges}
  {init : Fin n → ℤ} {form₀ : Form F (Fin n → F)}
  {o k m : ℕ} {rr : Route F n Y} {disp : Display F} {trial : Mem F}

variable [NeZero n]
local notation "r₀" => Old.replay τ file form₀
local notation "o₀" => Postorder.Split.cut (Prod.fst vs) k
local notation "l₀" => blockSize (Prod.fst vs) k
local notation "s₀" => pivotAt n file vs k
local notation "w₀" => paper file vs disp
local notation "count₀" => Prod.fst (Prod.fst vs) + Prod.fst (Prod.fst vs)

set_option maxHeartbeats 1100000
local notation "c₀" => rowBits n (Refill.File.rows file)
local notation "δ₀" => slack (Refill.File.rows file) π init
local notation "h₀" => handle file vs k
local notation "d₀" => Route.delay r₀ o₀ l₀
local notation "L₀" => Route.now r₀ o₀ l₀


def charge (a n : ℕ) (u : Route F n Y) (vs : Fast.Ranges) (π init : Fin n → ℤ) (k : ℕ) :=
  600*(Finset.card (March.deposits (u.delay (Postorder.Split.cut vs.1 k) (blockSize vs.1 k))
    (rowBits n a))+2)*(3*(NR15.Radius.slack a π init).toNat+1)+1

theorem chains (e : Old.Source τ file r β π p init J C W)
    (s : Scene τ file r β p init J C W vs.1 form₀) (f : DataAt τ file vs disp init form₀)
    (v : ∀ i, init i ≤ π i + 8) (h : m ≤ vs.1.1) :
    ∃ (u : ℕ → Camp F) (t : ℕ → ℕ),
      u 0 = begin w₀ (padAxes init 0) ∧
      (∀ j < m, Leg n file.rows w₀ j (u j) (u (j+1)) (t j) ∧
        t j ≤ charge file.rows n r₀ vs π init j) ∧
      Layer τ file vs disp π init form₀ m (u m) := by
  induction m with
  | zero =>
    exact ⟨fun _ => _,fun _ => 0,rfl,fun _ d => (Nat.not_lt_zero _ d).elim,start e s f v⟩
  | succ m ih =>
    obtain ⟨u,t,v₀,x,y⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨d,j,w,q,b⟩ := onward e s v f h y
    refine ⟨Function.update u (m+1) d,Function.update t m j,?_,?_,?_⟩
    · rwa [Function.update_of_ne (Nat.succ_ne_zero _).symm]
    · intro i a
      rw [Function.update_of_ne (Nat.ne_of_lt a)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl | k
      · rw [Function.update_self,Function.update_self];exact ⟨w,b⟩
      rw [Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ k)),
        Function.update_of_ne (Nat.ne_of_lt k)]
      exact x _ k
    rw [Function.update_self]
    exact q

theorem rounds_le {u : ℕ → Camp F} {t : ℕ → ℕ} {w : Paper F} {v : Mem ℤ}
    (z : u 0 = begin w v) (x : ∀ j < m, Leg n a w j (u j) (u (j+1)) (t j)) :
    Vault.rounds (u m).2 ≤ 2*∑ j ∈ range m, t j := by
  induction m with
  | zero =>
    rw [z];exact Nat.zero_le _
  | succ m ih =>
    have i := ih (fun j e => x j (Nat.lt_succ_of_lt e))
    obtain ⟨lib,y,p,u'⟩ := (x m (Nat.lt_succ_self _)).steps
    have b : Vault.rounds lib ≤ Vault.rounds (u m).2 + 2*t m := p.rounds_le
    rw [u',sum_range_succ,mul_add]
    exact b.trans (Nat.add_le_add_right i _)

end NR15.Small.Screen.Dual.Forecast.Sprint
