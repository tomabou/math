import NR15.Tier.SrBank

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


theorem move (e : DataAt τ file vs disp init form₀) (d : k < vs.1.1) :
    Moves r₀ o₀ l₀ s₀ count₀ (vector n file vs disp k) (vector n file vs disp (k+1)) := by
  have t : IsUnit (operator n file vs k) := change_unit (e.list.clear d)
  have u : operator n file vs k = changeAt s₀ (summed ((r₀).columns o₀ l₀)) := by
    rw [operator,column_sum (Recording.label τ) file vs form₀ k]
  intro i _
  rw [vector,vector,← u,Matrix.mulVec_mulVec,e.list.next d,
    Sparse.invert_pair (e.list.regular d.le) t,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp t),Matrix.one_mul]

def prepare (w : Paper F) (v : Mem ℤ) : Canvas F :=
  (w.2.1,(w.1.1.1.1.root,v,blank F),Sparse.grid w.2,bank w)

theorem prepare_ok (e : DataAt τ file vs disp init form₀)
    (w : Point τ r₀ file.rows (Branched.rowBits n file.rows) init 0 (firstTape F n) init init 1) :
    Picture τ r₀ file.rows (Branched.rowBits n file.rows) init 0 (firstTape F n) init init 1
      count₀ (vector n file vs disp 0) (prepare w₀ (padAxes init 0)) := by
  have u : (blade n file vs 0)⁻¹ = 1 := by
    rw [e.list.start];simp
  refine ⟨w,⟨e.raw.size,?_,?_,fresh_cap ..,rfl⟩,?_,rfl,?_⟩
  · exact e.label.trans (fresh_heads (F:=F) τ file.rows _).symm
  · exact (fresh_towers ..).symm
  · rw [transport_one]
    exact e.raw.depicts.value
  intro i _ j
  rw [vector,u,Matrix.one_mulVec,Matrix.one_mulVec]
  rfl

end NR15.Small.Screen.Dual.Forecast

