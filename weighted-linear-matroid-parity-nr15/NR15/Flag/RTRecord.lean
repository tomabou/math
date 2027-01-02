import NR15.Flag.RTTranslate
import NR15.Tier.XuPost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Z Z' : List (Fin n)} {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
  {S : Finset (Fin n)}
local notation "r₀" => Old.replay τ y H₀
local notation "c₀" => rowBits n (Refill.File.rows y)

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Small.Screen NR15.Small.Screen.Dual NR15.Small.Screen.Dual.Forecast NR53.Phys.Reader.Collect
open NR15.Watch NR53.Branched.Reduce.Peel Postorder.Split
variable {κ' : Replace.Packet F} {vs : Refill.Fast.Ranges} {q₀ q₁ p₁ : Fin n → ℤ}
  {H₁ : Form F (Fin n → F)}
local notation "y₁" => emptyPage n (Refill.File.rows y) (stamp τ) (padAxes q₀ 0) κ
local notation "y₂" => emptyPage n (Refill.File.rows y) (stamp τ) (padAxes q₁ 0) κ'
local notation "r₁" => Old.replay τ y₁ F₀
local notation "r₂" => Old.replay τ y₂ H₁

set_option maxHeartbeats 1300000
theorem below_at (c : Old.Scene τ y r α p init J C W vs.1 H₀) (b : o ≤ y.count)
    (a₁ : Sprint.Record τ y H₀ o κ q₀ P G F₀)
    (a₂ : Sprint.Record τ y H₀ y.count κ' q₁ p₁ D H₁)
    (u : ChildrenAt τ ((r₀).owner o) y.rows κ β ((r₀).contact o)
      G M ((r₀).basis o) q₀ P ((r₀).price o) c₀)
    (v : ∀ i, let d := (r₀).tall y.count i - (r₀).tall o i
      Paths n (zeroInput τ y.rows κ q₀) (zeroInput τ y.rows κ' q₁) i d ∧
      (d < spanAt κ' i.val → q₀ i = q₁ i)) :
    Below r₁ r₂ c₀ κ.1 κ'.1 (fun i => crown r₀ y.count i o) := by
  refine ⟨a₁.view.run,a₂.view.run,?_,?_,?_,?_⟩
  · intro k e i h j f
    obtain ⟨_,x⟩ := u.book
    obtain ⟨_,_,_,t,_⟩ := x.saved
    have k₁ := a₁.view.run
    have a := ((k₁ k e).join i j).mpr (.inr ⟨h,f⟩)
    have h₀ := join_after k₁ e le_rfl a
    have h₁ := (final_label (fun i => by simp [Recording.label])
      (Phys.Reader.binary τ) t.taped x.pairs x.full x.size i j).mp h₀
    exact Vote.joint_crown c.flow.rows b (u.sub i j h₁)
  · intro i
    have z := (v i).1.cost
    change (Repair.length (packetPile τ y.rows κ' q₁ i):ℤ) ≤
      Repair.length (packetPile τ y.rows κ q₀ i) + crown r₀ y.count i o at z
    rw [packet_length,packet_length] at z
    rw [show (r₁).tall κ.1 i = _ from final_length _ y₁ F₀ i,
      show (r₂).tall κ'.1 i = _ from final_length _ y₂ H₁ i]
    exact z
  · intro i t e
    exact a₁.view.below a₂.view (v i).1 e
  intro i e
  rw [a₁.leaf,a₂.leaf]
  exact (v i).2 (by rw [← show (r₂).tall κ'.1 i = (spanAt κ' i.val:ℤ)
                            from final_length _ y₂ H₁ _];exact e)


end NR15.Flag.RT
