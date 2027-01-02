import NR15.Tier.WoHistory
import NR15.Tier.WbDeliver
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



open NR15.Watch
variable {q' : Fin n → ℤ} {i j : Fin n}

open NR15.Small.Screen.Dual.Terminal
open NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner
variable {π' p' : Fin n → ℤ} {vs' : Fast.Ranges} {μ : Fin n → Prop}


theorem deliver_history (e : Old.Source τ file r β π p init J C W)
    (b : Extent n file.rows (file,vs)) (t : Fast.Good file vs) (l : file.root = canonical τ)
    (d : Displays file.rows J 0 disp) (g : Adjacent τ labels) (h : ∀ i, init i ≤ π i + 8) :
    ∃ w ticks, Tour n file.rows (Sparse.problem file vs disp labels init) w ticks ∧
      History τ file vs disp r β π p init J C W w ∧ ticks ≤ hours file.rows (widthDiff π init) := by
  obtain ⟨H,s,f⟩ := dataAt e b t l d
  obtain ⟨u,q,a₀,j,x⟩ := journal_chains e s f h le_rfl
  have limit := total_le (π:=π) q f (fun i h => (j i h).2)
  have legs := fun i h => (j i h).1
  rcases Nat.eq_zero_or_pos vs.1.1 with k | k
  · refine ⟨_,_,⟨f.extent,f.raw.size,u,q,a₀,legs,rfl,Or.inl ⟨k,rfl⟩⟩,?_,limit⟩
    have v := Terminal.source_point e s
    have w := initial_window (form₀:=H) e h
    have z := NR15.Radius.settled v w
    have c : file.count = 0 := by
      rw [← f.flow.blocks.last,k,f.flow.blocks.zero]
    rw [← c] at z
    have a₁ := Terminal.end_window s z
    have tr : Trail τ file vs π init H vs.1.1 (firstTape F n) init init 1 := by
      rw [k]
      exact (show Trail τ file vs π init H 0 (firstTape F n) init init 1 from by
        constructor
        rw [f.flow.blocks.zero]
        refine ⟨v,w,?_⟩
        intro j i hidden m
        rw [inv_one] at m
        have y : j = i := by_contra fun t => m (Matrix.one_apply_ne t)
        subst i
        exact (hidden j rfl).trans_le (e.cost j).le)
    have fee₀ : Gauge.rawFee n (padAxes init 0) = init := funext (fun i => pad_axis _ _ _)
    change History τ file vs disp r β π p init J C W
      (Observed.initial F n file.rows file.root (Gauge.rawFee n (padAxes init 0)),pairInit F n labels)
    rw [fee₀]
    refine ⟨_,_,_,_,_,noneAt,pairInit F n labels,s,f,tr,a₁,?_,?_,?_,?_⟩
    · rw [first_resume];exact first_indexed _ _ _
    · rw [first_resume];exact first_tinted _ _ _
    · rw [first_turn];exact gauge_start F g
    rw [first_resume,first_charges];rfl
  obtain ⟨_,_,_,_,x,_,_,win,tr,r⟩ := x
  obtain ⟨z,w,v,good,rfl,rfl,rfl,last⟩ := r k
  have y := x.math
  rw [f.flow.blocks.last] at y win
  refine ⟨_,_,⟨f.extent,f.raw.size,u,q,a₀,legs,rfl,Or.inr
    ⟨k,z,w,v,good,rfl,_,X,inferInstance,τ,Old.replay τ file H,last⟩⟩,?_,limit⟩
  have t := NR15.Radius.settled y win
  have done := end_window s t
  obtain ⟨_,_,_,j,_⟩ := t.table
  obtain ⟨_,b⟩ := j.clean
  have l : Indexed n file.rows (Observed.result n z).1 (directory n file.rows z) :=
    ⟨w.length,w.count,w.map b⟩
  exact ⟨_,_,_,_,_,_,_,s,f,tr,done,l,ready_tinted w,(gauge_start F g).merge _,rfl⟩

end NR15.Small.Screen.Dual.Forecast.Sprint


