import NR15.Tier.SrShear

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


abbrev RouteState (F : Type) := Canvas F × Cabinet F

def blankCab (F : Type) [Field F] : Cabinet F :=
  ((((((0,0),fun _ => 0,fun _ _ => 0,fun _ => 0),fun _ => 0),0,0,fun _ => 0),0,fun _ _ => 0),blank F)

def seed (w : Paper F) (v : Mem ℤ) : RouteState F := (prepare w v,blankCab F)

structure Link (n a : ℕ) (w : Paper F) (k : ℕ) (x y : RouteState F) (b : ℕ) : Prop where
  size : x.1.1 = (n,a)
  count : x.1.trials.1 = total w + total w
  runs : ∃ v, Dual.Trace (x.1.start (draw (w.1,k))) v b ∧ y = (resume v,v.1.1.1)

def AtCut (τ : Reprice.Task X n) (file : Refill.File F) (vs : Fast.Ranges) (disp : Display F)
    (init : Fin n → ℤ) (form₀ : Form F (Fin n → F)) (k : ℕ) (b : RouteState F) : Prop :=
  ∃ κ π p G, Picture τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init (Postorder.Split.cut vs.1 k) κ π p G
      (vs.1.1 + vs.1.1) (vector n file vs disp k) b.1 ∧
    Scale n file.rows k (zeroInput τ file.rows κ π) ∧
    (0 < k → ∃ z, Terminal.Licensed n file.rows z ∧ b.2 = Uncut.thin z ∧
      κ = record (Uncut.thin z) ∧ π = leafPrice n (Uncut.thin z) ∧
      p = evalAt n (Uncut.thin z).1.1.1.2)

theorem born (e : Old.Source τ file r β π p init J C W)
    (s : Scene τ file r β p init J C W vs.1 form₀) (f : DataAt τ file vs disp init form₀) :
    AtCut τ file vs disp init form₀ 0 (seed w₀ (padAxes init 0)) := by
  unfold AtCut
  rw [f.flow.blocks.zero]
  exact ⟨_,_,_,_,prepare_ok f (Terminal.source_point e s),fresh_order ..,
    fun h => (Nat.not_lt_zero _ h).elim⟩

variable {b₁ : RouteState F}

theorem onward (f : DataAt τ file vs disp init form₀) (e : k < vs.1.1)
    (x : AtCut τ file vs disp init form₀ k b₁) :
    ∃ d j, Link n file.rows w₀ k b₁ d j ∧ AtCut τ file vs disp init form₀ (k+1) d := by
  obtain ⟨_,_,_,_,h,u,_⟩ := x
  obtain ⟨z,L,v,t,q,b,w,j,h',u'⟩ := traverse (f.flow.interval e) h u (plan f e) (move f e)
  rw [f.flow.length e] at h'
  refine ⟨_,t,⟨h.core.shape,h.trials,v,j,rfl⟩,_,_,_,_,h',u',?_⟩
  intro _
  exact ⟨_,allowed (f.flow.interval e) q u b (e.trans_le f.extent.blocks),w.current.thin_eq,rfl,rfl,rfl⟩

end NR15.Small.Screen.Dual.Forecast
