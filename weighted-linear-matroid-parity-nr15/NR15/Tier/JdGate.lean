import NR15.Tier.GgGroup
import NR15.Tier.GiCount
import NR15.Shoal.Material
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

open NR15.Radius NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
local notation "S₀" => batch n d p H v old newer z x

open NR15.Filtered NR15.Reel NR15.Log NR53.Branched.Refill
open Matrix
variable {κ κ' : Replace.Packet F} {μ : Fin n → Prop}


theorem changes_exact (g : BoardReady τ A w L J l s α q A₀) :
    (fun i : Fin n => s.run.old n i ≠ s.run.start n i) =
      hits (Branched.layout τ) s.input.old s.input.next := by
  funext i
  apply propext
  refine ⟨inside g,?_⟩
  intro h
  obtain ⟨j,e,c,rfl⟩ := (Branched.layout τ).real.mp h
  change s.input.fees _ ≠ (s.input.fill s.pairs).2.2 _
  rw [g.count,Raise.on_leg g.holds.names]
  have y := Raise.change_bit s.input j
  rw [ite_eq_left e] at y
  omega

def charged (κ : Replace.Packet F) (μ : Fin n → Prop) :=
  marked κ μ 0 κ.1

theorem chronological (κ : Replace.Packet F) (μ : Fin n → Prop) :
    charged κ μ = chain (NR15.Reel.step n κ)
      (fun o => ∃ i, μ i ∧ (κ.2.1.2 o).2.2.2.2 i.val = true) κ.1 := by
  rw [charged,NR15.Reel.marked]
  simp only [Nat.zero_add]
  apply NR15.Filtered.same
  intro k _
  exact exists_congr fun _ => and_comm

theorem pulls_full
    (h : Pulls D (Old.basis n κ' κ'.1) (Gauge.relabel (Old.basis n κ κ.1) G)) :
    NR15.Reel.full n κ' 0 κ'.1 * D = G * NR15.Reel.full n κ 0 κ.1 := by
  rw [NR15.Reel.basis,NR15.Reel.basis] at h
  ext i j
  have r := h (Pi.single i 1)
  simp only [Gauge.relabel,LinearMap.comp_apply,Matrix.toLin'_apply,
    Matrix.mulVec_single_one,Matrix.col] at r
  simpa [Matrix.mul_apply,mul_comm,Matrix.mulVec,dotProduct] using congrFun r j

end NR15.Shoal
