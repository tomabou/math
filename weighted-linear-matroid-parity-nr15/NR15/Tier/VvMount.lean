import NR15.Tier.VuMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000

open Branched.Rescan.Renew

open NR15.Log NR15.Filtered
variable {G G' : Matrix (Fin n) (Fin n) F} {op : Sparse.Diagonal F}
  {A₀ B₀ : Matrix (Fin m) (Fin m) F} {H H' : Form F (Fin m → F)}
  {κ' : Replace.Packet F}
local notation "patch" => hot_output solver D
local notation "newAt" => hot_shift solver D b
local notation "P₀" => Old.replay τ (Sparse.Input.file (xp)) H
local notation "P₁" => Old.replay τ (page (yp)) H'
local notation "check" => checkpoints (Prod.fst (Sparse.Input.spans (xp)))

open NR15.Reel



open NR53.Repair.Actual.Middle.Veil.Prefixes
def allWarm (D : Data F) (α : Spin.Structure (Fin n)) :=
  ∀ i ∈ α.zone, ∃ j, D.heads i.val = D.heads j.val ∧ D.old n j ≠ D.start n j

namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem normal_out (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) :
    Normal m (yp).1.1.1 := by
  obtain ⟨V,τ,l,t⟩ := f.task
  have a := f.input l t
  obtain ⟨P,Y,A,j₁,r⟩ := f.ready.kept
  obtain ⟨T,B,y,z,g⟩ := component f.root j₁ r f.ready.layout.closed
  have m₀ := f.quota q
  have odd : ∀ i, Branched.signs side i % 2 = 1 := by
    intro i
    unfold Branched.signs
    split <;> decide
  obtain ⟨_,_,_,o,x⟩ := a.hot_history m₀ h l f.full f.count g z y odd
  have k := Sparse.listed (y:=(xp).file) o.book a.extent.width a.valid
  have w₁ := m₀.limit f.full (xp).file.rows (e 0) (active e f.full.size 0)
  have w₂ := f.tinted (by rw [s];exact d₀)
  obtain ⟨_,_,v⟩ := x.revised o (f.local_normal u s w) w₁
    (μ:=μ₁) (fun _ t => (not_not.mp t).symm) k w₂

  exact v.rated

theorem not_cool (r : allWarm D α) : D.cool j ≠ true := by
  have d := active e f.full.size 0
  obtain ⟨i,m,g⟩ := r _ (f.root.sub d)
  intro p
  apply g
  apply f.cold p
  have y := (f.area _).mp d
  rw [f.area]
  simp only [Data.mark,members,f.ready.width,tab_in _ _ (Fin.isLt _),decide_eq_true_eq] at y ⊢
  exact m.symm.trans y

end Focus

theorem Prepared.tiled (t : Prepared D book α J side) (f₁ : allWarm D α)
    (u : Glue.RowFirst n D.lit) (iss : Issuer F) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (r₀ : y.tape = (patch).1.1)
    (prices : ∀ i : Fin n, y.table.2 i.val = (patch).2.1 i.val) :
    Tiled n y y.count (earlier D n D.size) := by
  let M := fun k => Tiled n y (hot_shift solver D (cut D.runs.1 k)) (earlier D n k)
  have v : M D.size := by
    apply t.combine
    · dsimp only [M]
      rw [t.directory.indexed.partition.zero,(t.hot_maps (solver:=solver)).2.1]
      exact Tiled.blank ..
    intro m _ γ j b e f z
    have r := f.not_cool f₁
    have a := f.normal_out u h s w d₀ q
    obtain ⟨v,g⟩ := f.hot_stored iss h r
    dsimp only [M] at z ⊢
    rw [f.slots.first] at z
    rw [f.prefix_eq,f.slots.last,f.times,g]
    apply z.grow f.disjoint_prefix _ a
    exact z.extract f.disjoint_prefix (by rw [r₀];exact v.tape) a
      (Glue.ranked_order u D.width f.ready.width f.order) (fun i => (prices _).trans (v.prices i))
  dsimp only [M] at v
  have k : cut D.runs.1 D.size = D.file.count := t.directory.indexed.partition.last
  rw [k,(t.hot_maps (solver:=solver)).2.2,← r₀] at v
  exact v

end NR53.Repair.Actual.Forest.Review
