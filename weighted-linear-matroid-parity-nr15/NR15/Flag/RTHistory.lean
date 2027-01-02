import NR15.Flag.RTFew
import NR15.Tier.YfResult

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

open NR53.Repair.Actual.Sparse
variable {disp : Display F} {w : Sparse.Stage F}
local notation "κ₂" => Gauge.resume κ' q₁
local notation "y₃" => emptyPage n (Refill.File.rows y) (Refill.File.root y)
  (padAxes (Gauge.charges κ' q₁) 0) κ₂
variable {H₂ : Form F (Fin n → F)}
local notation "r₃" => Old.replay τ y₃ H₂

set_option maxHeartbeats 1300000
theorem prices (a₀ : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W vs.1 H₀)
    (f : DataAt τ y vs disp init H₀) (g : ∀ i, init i ≤ π i + 8)
    (t : Trail τ y vs π init H₀ vs.1.1 κ' q₁ p₁ D)
    (h : RunsTo r₃ c₀ (κ₂).1) (q : Quoted r₃ (κ₂).1 κ₂)
    (l : Seen (Recording.label τ) S π H₀ r₀ y.count) :
    Advances r₀ r₃ y.count (κ₂).1 S := by
  have z := t.edge
  rw [f.flow.blocks.last] at z
  obtain ⟨H₁,u⟩ := z.recorded a₀ c le_rfl
  obtain ⟨β,M,b⟩ := z.point.table
  have x := Edge.projected a₀ c le_rfl b
  intro o e p A g₁ l₁
  obtain ⟨i,r,v⟩ := proceeds a₀ c f g t u l o e p A g₁ l₁
  exact ⟨i,r,recoated (y:=y₂) (y':=y₃) (H₀:=H₁) (F₀:=H₂)
    x u.view.run rfl (fun j => (pad_axis _ _ j).symm) h q r v⟩

theorem history (h : Sprint.History τ y vs disp r α π p init J C W w)
    (a₀ : Old.Source τ y r α π p init J C W)
    (g : ∀ i, init i ≤ π i + 8) (a : ∀ i, π i ≠ init i → i ∈ S)
    (v : Wide n y.tape)
    (l : ∀ H₀, physical H₀ = J → Seen (Recording.label τ) S π H₀ (Old.replay τ y H₀) y.count) :
    Few w.1.1.1.tape S := by
  obtain ⟨form,κ₁,q₂,P₂,D₂,w₁,op,c,f,t,s,g',l',u',rfl⟩ := h.record
  obtain ⟨γ,D,M,y₀,e,d⟩ := s.outcome a₀
  let x := emptyPage n y.rows y.root (padAxes (Gauge.charges κ₁ q₂) 0) (Gauge.resume κ₁ q₂)
  have a₁ : Refill.Fast.Good x w₁ := g'.good _ _
  obtain ⟨H₂,z⟩ := y₀.scene a₁.partition
  have b := quoted y₀ H₂
  have δ := slack_nonneg y.rows π init
  have h₁ := prices a₀ c f g t (H₂:=H₂) z.flow.rows b (l _ c.raw)
  exact few c.flow.rows z.flow.rows (s.nearly a₀ c v δ (H₀:=H₂) z.flow.rows)
    h₁ (budget _ a) b


end NR15.Flag.RT
