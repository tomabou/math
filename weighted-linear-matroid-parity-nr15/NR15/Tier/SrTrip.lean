import NR15.Tier.SrTour

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast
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


theorem chains (e : Old.Source τ file r β π p init J C W)
    (s : Scene τ file r β p init J C W vs.1 form₀) (f : DataAt τ file vs disp init form₀)
    (h : m ≤ vs.1.1) :
    ∃ (u : ℕ → RouteState F) (t : ℕ → ℕ),
      u 0 = seed w₀ (padAxes init 0) ∧
      (∀ j < m, Link n file.rows w₀ j (u j) (u (j+1)) (t j)) ∧
      AtCut τ file vs disp init form₀ m (u m) := by
  induction m with
  | zero =>
    exact ⟨fun _ => _,fun _ => 0,rfl,fun _ v => (Nat.not_lt_zero _ v).elim,born e s f⟩
  | succ m ih =>
    obtain ⟨u,t,v,x,y⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨d,j,w,q⟩ := onward f h y
    refine ⟨Function.update u (m+1) d,Function.update t m j,?_,?_,?_⟩
    · rwa [Function.update_of_ne (Nat.succ_ne_zero _).symm]
    · intro i a
      rw [Function.update_of_ne (Nat.ne_of_lt a)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl | k
      · rw [Function.update_self,Function.update_self];exact w
      rw [Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ k)),
        Function.update_of_ne (Nat.ne_of_lt k)]
      exact x _ k
    rw [Function.update_self]
    exact q

def prep (x : Sparse.Input F) := paper x.file x.spans x.1.2

structure Tour (n a : ℕ) (x : Sparse.Input F) (w : Sparse.Stage F) (b : ℕ) : Prop where
  shape : Sparse.Extent n a x.1.1
  size : x.1.2.1 = (n,a)
  path : ∃ (u : ℕ → RouteState F) (t : ℕ → ℕ), u 0 = seed (prep x) x.2.2 ∧
    (∀ j < x.limit, Link n a (prep x) j (u j) (u (j+1)) (t j)) ∧
    b = ∑ j ∈ range x.limit, t j ∧
    ((x.limit = 0 ∧ w = Sparse.Input.entry n a x) ∨
      (0 < x.limit ∧ ∃ z, Terminal.Licensed n a z ∧ (u x.limit).2 = Uncut.thin z ∧
        w = Terminal.dispatch n a x.file.root x.2.1 z))

end NR15.Small.Screen.Dual.Forecast
