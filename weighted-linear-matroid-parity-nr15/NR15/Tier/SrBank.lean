import NR15.Tier.SrDraft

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


def draw (h : Handle F) : Header :=
  ((h.quote,h.length),(h.index+h.index,h.index+h.index+1),tab 0 h.file.width h.group)

def vector (n : ℕ) [NeZero n] (file : Refill.File F) (vs : Fast.Ranges) (disp : Display F)
    (k j : ℕ) : Fin n → F :=
  (blade n file vs k)⁻¹ *ᵥ fun i => (bank (paper file vs disp)).2 j i.val

theorem invert (b : Listed n a file vs) (d : k ≤ vs.1.1) (j : ℕ) (u : Mem F)
    (e : (bank w₀).2 j = lift n (file,vs) k u) (t : Copied u x) :
    vector n file vs disp k j = x := by
  have m := lift_value b d t
  have z : (fun i : Fin n => (bank w₀).2 j i.val) = blade n file vs k *ᵥ x := by
    rw [e]
    exact funext m
  rw [vector,z,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (b.regular d)),Matrix.one_mulVec]

theorem plan (e : DataAt τ file vs disp init form₀) (d : k < vs.1.1) :
    Blueprint r₀ o₀ l₀ s₀ count₀ (vector n file vs disp k) (draw (handle file vs k)) := by
  have w : (handle file vs k).file.width = n := e.list.width
  obtain ⟨l,u⟩ := keep (w:=w₀) d
  have h := e.focal d
  refine ⟨e.list.quote d,e.list.elapsed d _ _,?_,show k+k < count₀ by omega,
    show k+k+1 < count₀ by omega,?_,?_⟩
  · intro i j
    change tab 0 _ (handle file vs k).group i.val = tab 0 _ (handle file vs k).group j.val ↔ _
    rw [w,tab_in _ _ i.isLt,tab_in _ _ j.isLt,e.list.label h.labels d i,e.list.label h.labels d j,
      Fin.val_inj]
    rfl
  · apply invert e.list d.le _ (source (handle file vs k))
    · rw [← e.list.width]
      exact l
    intro i
    rw [source,w,tab_in _ _ i.isLt]
    exact h.column i
  apply invert e.list d.le _ (delay (handle file vs k) (forward (file,vs) disp k))
  · rw [← e.list.width]
    exact u
  intro i
  rw [delay,w,tab_in _ _ i.isLt]
  exact h.late (e.exposed d) i

end NR15.Small.Screen.Dual.Forecast

