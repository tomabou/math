import NR15.Flag.RTRetie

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

open NR15.Coat NR15.Canopy NR53.Branched.Reduce
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Small.Screen Gauge NR53.Phys.Reader.Collect Roll
variable {y' : Refill.File F} {A : Finset (Fin n)} {g h : ℤ}
local notation "V₀" => Old.replay τ y' F₀
local notation "z₀" => Gauge.fresh (Refill.File.tape y) π
local notation "a₀" => Gauge.charges (Refill.File.tape y) π
local notation "p₀" => emptyPage n (Refill.File.rows y) (NR15.Small.Screen.Dual.stamp τ)
  (padAxes a₀ 0) (Prod.fst z₀)

set_option maxHeartbeats 1100000 in
theorem recoated (e : Old.Source τ y r β π p π J C M)
    (q : RunsTo r₀ c₀ y.count)
    (f : y'.tape = Gauge.resume y.tape π) (d : ∀ i, a₀ i = y'.table.2 i.val)
    (w : RunsTo V₀ c₀ y'.count) (k : Quoted V₀ y'.count y'.tape)
    (p₁ : i ∈ A) (v : Bounded (targets r₀ y.count i S A g) (interval r₀ y.count i) h) :
    Bounded (targets V₀ y'.count i S A g) (interval V₀ y'.count i) h := by
  have even : ∀ i, tones n y.rows i % 2 = 1 := Branched.sign_odd c₀
  obtain ⟨γ,b⟩ := Gauge.trimmed e.book even (fees:=padAxes π 0)
    (fun i => (pad_axis _ _ i).symm) e.toll
  have t := trimmed_source e b
  obtain ⟨H,u,j,_⟩ := viewed t (packet_mounted (file:=y))
  let r₁ := Old.replay τ p₀ H
  have x : RunsTo r₁ c₀ (p₀).count := u.run
  have z : y'.tape = Retie.next n (p₀).tape (z₀).2.2 := f
  have pr : ∀ i, a₀ i = (z₀).2.2 i.val := fun i => rfl
  have m : Matches r₁ V₀ c₀ (p₀).count := retied t pr z d x w
  have len : y'.count = (p₀).count := by unfold Refill.File.count;rw [f];rfl
  have broad : Peel.Wide n (p₀).tape := by
    obtain ⟨xs,_,d⟩ := b.trace
    exact Peel.wide d
  rw [len] at k ⊢
  exact rebound (quoted t H) k rfl z m (peel q (quoted e H₀) x (quoted t H) broad b.trace p₁ v)


end NR15.Flag.RT
