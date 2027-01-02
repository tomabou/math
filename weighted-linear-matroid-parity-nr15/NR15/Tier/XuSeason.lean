import NR15.Tier.XrWhole
import NR15.Tier.XqSeek
import NR15.Tier.XvCount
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
open NR53.Phys.Uncut NR15.Small.Screen.Archive
variable {q' : Fin n → ℤ} {i j : Fin n}



open NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner
local notation "z₀'" => zeroInput τ (Refill.File.rows file)
local notation "y₁" => emptyPage n (Refill.File.rows file) (stamp τ) (padAxes q' 0) κ
local notation "r₁" => Old.replay τ y₁ H₀

variable {F₀ : Form F (Fin n → F)} {q₁ p₁ : Fin n → ℤ}
local notation "y₂" => emptyPage n (Refill.File.rows file) (stamp τ) (padAxes q₁ 0) κ'
local notation "r₂" => Old.replay τ y₂ F₀

open NR15.Canopy NR15.Small.Screen.Dual.Terminal NR15.Vote
variable {Λ : ℤ} {μ : Fin n → Prop} {w₂ v₂ : Route F n (Fin n)}
  {m' : ℕ} {vs' : Fast.Ranges}
local notation "G₀" => Gauge.turn τ κ' q₁ (1 : Matrix (Fin n) (Fin n) F)
local notation "cc" => checkpoints (Prod.fst vs)


theorem suffix_segment (x : Segment rr color k m s) (d : k ≤ o) (e : o < k+m) :
    Segment rr color o (k+m-o) s := by
  refine ⟨by omega,?_,?_⟩
  · intro j b
    rw [show o+j = k+(o+j-k) by omega]
    exact x.rows _ (by omega)
  intro j b
  rw [show o+j = k+(o+j-k) by omega]
  exact x.same _ (by omega)

theorem Trail.season (t : Trail τ file vs π init form₀ vs.1.1 κ' q₁ p₁ D)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀) (v : Wide n file.tape)
    (u : Record τ file form₀ file.count κ' q₁ p₁ D F₀)
    (x : Coat.Short c₀ file.tape) (z : Coating r₂ v₂ w₂ c₀ κ'.1 m' G₀)
    (j : δ₀ ≤ Λ) (b : ∀ i, ¬ μ i → init i = π i) :
    Season r₀ r₂ v₂ w₂ c₀ file.count κ'.1 m' π init δ₀ G₀ cc μ Λ := by
  refine ⟨c.flow.rows,x,fun i k e _ => v k e,z,slack_nonneg _ _ _,j,?_,b,?_,?_⟩
  · rintro _ ⟨k,e,rfl⟩
    exact f.flow.blocks.upper e
  · rintro _ ⟨k,e,rfl⟩
    exact t.seek a c f v u le_rfl e
  rintro _ ⟨m,e,rfl⟩ k y
  obtain ⟨o,h,bnd,h₁⟩ := f.flow.blocks.inside (y.trans_le (f.flow.blocks.upper e))
  have h₂ : o+1 ≤ m := by
    by_contra! p
    exact (lt_irrefl _) (y.trans_le ((f.flow.blocks.mono (by omega : m ≤ o) h.le).trans bnd))
  rw [← f.flow.length h] at h₁
  have g := suffix_segment (f.flow.interval h) bnd h₁
  refine ⟨_,_,g,?_,?_⟩
  · rw [Nat.add_sub_cancel' h₁.le,f.flow.length h]
    exact f.flow.blocks.mono h₂ e
  rw [Nat.add_sub_cancel' h₁.le,f.flow.length h]
  exact t.seek a c f v u h₂ e

end NR15.Small.Screen.Dual.Forecast.Sprint
