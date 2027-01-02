import NR15.Tier.XvCount
import NR15.Tier.WoUniform
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Terminal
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


open Postorder.Split Contacts.Remap Branched.Refill Old Gauge Sparse
variable [NeZero n] {file : Refill.File F}
  {init π' p' : Fin n → ℤ} {cuts : Postorder.Split.Table} {form₀ : Form F (Fin n → F)}
  {o : ℕ} {rr : Route F n Y}

open NR15.Radius NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner
variable {δ₀ : ℤ} {i j : Fin n} {vs vs' : Fast.Ranges}
local notation "r₀" => Old.replay τ file form₀
local notation "file₁" => emptyPage n (Refill.File.rows file) (Refill.File.root file) (padAxes π' 0) κ'
local notation "r₁" => Old.replay τ file₁ H₀
local notation "c₀" => rowBits n (Refill.File.rows file)
local notation "c₁" => Recording.label τ
set_option maxHeartbeats 1200000
variable {μ : Fin n → Prop} {bit bit' : ℕ → Bool} {k m : ℕ}



variable {Λ : ℤ}

theorem Stitched.widen (x : Stitched δ₀ τ file β p init J C W κ' π' p' G)
    (e : δ₀ ≤ Λ) : Stitched Λ τ file β p init J C W κ' π' p' G := by
  obtain ⟨γ,D,M,b,c,d,y⟩ := x.pending
  exact ⟨x.pair,x.toll,⟨γ,D,M,b,c,d.widen e,y⟩,x.lengths⟩

theorem Stitched.loose_bound (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (v : Wide n file.tape) (d : 0 ≤ Λ) (s : δ₀ ≤ Λ)
    (x : Stitched δ₀ τ file β p init J C W κ' π' p' G)
    (b : Sparse.Listed n file.rows file vs)
    (b' : Indexed n file.rows κ' vs')
    (u : Tinted n file.rows file.tape vs)
    (u' : Tinted n file.rows κ' vs') (μ : Fin n → Prop) (i : Fin n)
    (q : RunsTo r₁ c₀ κ'.1) :
    ((loose r₀ r₀ file.count (checkpoints vs.1) μ Λ i).card:ℤ) ≤ 8*Λ+10 ∧
    ((loose r₀ r₁ κ'.1 (checkpoints vs.1) μ Λ i).card:ℤ) ≤ 8*Λ+10 := by
  obtain ⟨_,w⟩ := u
  obtain ⟨_,g⟩ := u'
  have e : 0 ≤ Λ+1 := by omega
  obtain ⟨k,h,t,j,b₀,b₁⟩ := (x.widen (show δ₀ ≤ Λ+1 by omega)).counted (H₀:=H₀)
    a c v e b b' w g μ i
  have p₀ : cut vs.1 k ∈ checkpoints vs.1 := ⟨k,h,rfl⟩
  have g₀ := Finset.card_le_card (loose_sub c.flow.rows p₀ d j.pre)
  have g₁ := Finset.card_le_card (loose_sub q p₀ d j.pre)
  rw [show 8*Λ+10 = 8*(Λ+1)+2 by ring]
  exact ⟨le_trans (Int.ofNat_le.mpr g₀) b₀,le_trans (Int.ofNat_le.mpr g₁) b₁⟩

end NR15.Small.Screen.Dual.Terminal
