import NR15.Tier.SrProbe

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


abbrev Draft (F : Type) := Display F × Grid F
abbrev Paper (F : Type) := Fast.Cache F × Display F

def source (w : Handle F) :=
  tab 0 w.file.width w.columnAt

def delay (w : Handle F) (x : Display F) :=
  tab 0 w.file.width (w.late x)

def next (w : Handle F) (d : Draft F) : Draft F :=
  let n := w.file.width
  let k := w.index
  let u := (w.file,w.spans)
  let s := lift n u k (source w)
  let l := lift n u k (delay w d.1)
  (Sparse.update ((u,true,k),d.1),store (store d.2 (k+k) s) (k+k+1) l)

def run (u : Paper F) :=
  scan ((u.2,(fun _ _ => 0)) : Draft F) (fun k d => next (u.1,k) d)

def paper (file : Refill.File F) (vs : Fast.Ranges) (d : Display F) : Paper F :=
  (Fast.cache file vs,d)

theorem run_next (u : Paper F) (m : ℕ) : run u (m+1) = next (u.1,m) (run u m) := rfl

theorem run_first (u : Paper F) (m : ℕ) :
    (run u m).1 = forward u.1.1.1 u.2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [run_next,forward_next,← ih]
    rfl

variable {w : Paper F}

theorem keep (e : k < m) :
    let h : Handle F := (w.1,k)
    let d := (run w m).2
    let x := forward w.1.1.1 w.2 k
    d (k+k) = lift h.file.width (h.file,h.spans) k (source h) ∧
      d (k+k+1) = lift h.file.width (h.file,h.spans) k (delay h x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [run_next]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|j
    · simp only [next,Handle.index,store_same,store_other _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)),
        run_first,and_self]
    simp only [next,Handle.index,store_other _ _ (show k+k ≠ m+m+1 by omega),
      store_other _ _ (show k+k ≠ m+m by omega),
      store_other _ _ (show k+k+1 ≠ m+m+1 by omega),
      store_other _ _ (show k+k+1 ≠ m+m by omega)]
    exact ih j

def total (w : Paper F) := w.1.1.1.2.1.1

def bank (w : Paper F) : Slate F :=
  (total w + total w,(run w (total w)).2)

end NR15.Small.Screen.Dual.Forecast

