import NR15.Tier.WoNear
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

theorem Stitched.counted (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (v : Wide n file.tape) (d : 0 ≤ δ₀)
    (x : Stitched δ₀ τ file β p init J C W κ' π' p' G)
    (b : Sparse.Listed n file.rows file vs)
    (b' : Indexed n file.rows κ' vs')
    (u : Uniform c₀ file.tape vs.1 bit)
    (u' : Uniform c₀ κ' vs'.1 bit') (μ : Fin n → Prop) (i : Fin n) :
    ∃ k ≤ vs.1.1, ∃ t,
      Margin r₀ c₀ μ file.count (cut vs.1 k) t i ∧
      ((exposed r₀ file.count μ i ((r₀).tall (cut vs.1 k) i - δ₀)).card:ℤ) ≤ 8*δ₀+2 ∧
      ((exposed r₁ κ'.1 μ i ((r₀).tall (cut vs.1 k) i - δ₀)).card:ℤ) ≤ 8*δ₀+2 := by
  obtain ⟨γ,D,M,e,f,j⟩ := x.outcome a
  have h : Fast.Good file₁ vs' := b'.good _ _
  obtain ⟨H,g⟩ := e.scene h.partition
  obtain ⟨k,z,t,l⟩ := u.margin (H₀:=form₀) (τ:=τ) b.good μ i
  have m : Nearby r₀ r₀ file.count file.count δ₀ i := ⟨d,le_rfl,fun j => by simpa using d⟩
  have w : RunsTo r₀ c₀ file.count := c.flow.rows
  have w' : RunsTo (Old.replay τ file₁ H) c₀ κ'.1 := g.flow.rows
  have y := Sparse.listed e.book rfl h
  have k₀ := u.keyedAt (H₀:=form₀) (τ:=τ) b
  have k₁ := u'.keyedAt (H₀:=H) (τ:=τ) y
  have u₁ := exposed_keyed w w' l (x.nearly a c v d w' _) k₁
  exact ⟨k,z,t,l,exposed_keyed w w l m k₀,u₁⟩

end NR15.Small.Screen.Dual.Terminal
