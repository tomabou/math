import NR15.Tier.SrFreshCore

/-! A vector traversal uses the old rectangular kernel with zero
matrix rows. Listing the old operator requires no row assumptions
in this case since all axes have the same temporary color. -/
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


def narrow (n : ℕ) (u : Mem F) : Display F := ((n,0),fun _ _ => 0,u)

def lift (n : ℕ) (x : Fast.Input F) (k : ℕ) (u : Mem F) :=
  (Sparse.pass ((x,false,k),narrow n u)).2.2

theorem narrow_display (w : Copied trial x) : Displays 0 (0 : Matrix (Fin n) (Fin n) F) x
    (narrow n trial) :=
  ⟨rfl,by intro v;simp,fun _ _ a => (a rfl).elim,fun _ _ h =>
    (Nat.not_lt_zero _ h).elim,w⟩

theorem lift_value [NeZero n] (b : Listed n a file vs)
    (e : k ≤ vs.1.1) (w : Copied trial x) :
    Copied (lift n (file,vs) k trial) (blade n file vs k *ᵥ x) := by
  have d : Listed n 0 file vs :=
    ⟨b.width,b.good,b.pivot,b.off,fun _ _ _ _ => by simp [Branched.rowBits]⟩
  exact (d.direct e (narrow_display w)).source

def forward (t : Fast.Input F) (x : Display F) (k : ℕ) :=
  Sparse.pass ((t,true,k),x)

theorem forward_width (t : Fast.Input F) (x : Display F) (k : ℕ) :
    (forward t x k).1 = x.1 := Sparse.sameSize _ _

theorem forward_next (t : Fast.Input F) (x : Display F) (k : ℕ) :
    forward t x (k+1) = Sparse.update ((t,true,k),forward t x k) := rfl

def price (n a : ℕ) := 6*Sparse.areaCost n a

theorem cost_base (n a : ℕ) : Sparse.areaCost n a ≤ price n a :=
  le_mul_of_one_le_left (zero_le_one.trans (area_room _ _).1) (by norm_num)

theorem lift_cost (n : ℕ) (e : k ≤ 4*a+2) :
    (k:ℝ)*Sparse.areaCost n 0 ≤ price n a := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e)
    (zero_le_one.trans (area_room n 0).1)).trans ?_
  unfold price Sparse.areaCost
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

end NR15.Small.Screen.Dual.Forecast

