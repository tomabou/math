import NR15.Tier.XrWhole
import NR15.Tier.CzStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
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


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat

open NR53.Branched.Reduce.Peel Wedge.Spin.Fold
variable {w' : Route F n (Fin n)}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Small.Screen Gauge NR53.Phys.Reader.Collect Roll
variable {y' : Refill.File F}
local notation "U₀" => Old.replay τ y H₀
local notation "V₀" => Old.replay τ y' F₀
local notation "c₀" => rowBits n (Refill.File.rows y)
local notation "z₀" => Gauge.fresh (Refill.File.tape y) π
local notation "a₀" => Gauge.charges (Refill.File.tape y) π
local notation "D₀" => Gauge.turn τ (Refill.File.tape y) π (1 : Matrix (Fin n) (Fin n) F)
local notation "p₀" => emptyPage n (Refill.File.rows y) (NR15.Small.Screen.Dual.stamp τ) (padAxes a₀ 0) (Prod.fst z₀)


open NR15.Canopy NR53.Branched.Reduce


open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
set_option maxHeartbeats 850000 in
theorem after_resume (e : Old.Source τ y r β π p π J C M)
    (g : y'.tape = Gauge.resume y.tape π) (d : ∀ i, a₀ i = y'.table.2 i.val)
    (w : RunsTo V₀ c₀ y'.count)
    (gate : Set (Fin n) → Bool → Prop) (i : Fin n) :
    amount n y'.tape (c₀) gate i ≤ amount n y.tape (c₀) gate i := by
  have even : ∀ i, tones n y.rows i % 2 = 1 := Branched.sign_odd c₀
  obtain ⟨γ,b⟩ := Gauge.trimmed e.book even (fees:=padAxes π 0)
    (fun i => (pad_axis _ _ i).symm) e.toll
  have t := trimmed_source e b
  obtain ⟨H,u,j,_⟩ := viewed t (packet_mounted (file:=y))
  let v := Old.replay τ p₀ H
  have x : RunsTo v c₀ (p₀).count := u.run
  have z : y'.tape = Retie.next n (p₀).tape (z₀).2.2 := g
  have pr : ∀ i, a₀ i = (z₀).2.2 i.val := fun i => rfl
  have p₁ : Matches v V₀ c₀ (p₀).count := retied t pr z d x w
  have len : y'.count = (p₀).count := by unfold Refill.File.count;rw [g];rfl

  have l : amount n y'.tape (c₀) gate i = amount n (p₀).tape (c₀) gate i := by
    rw [amount,amount,show y'.tape.1 = (p₀).tape.1 from len]
    refine sum_congr rfl ?_
    intro k h
    have k₁ : k < (p₀).count := mem_range.mp h
    have area : Old.area n (p₀).tape k = Old.area n y'.tape k := p₁.zone k k₁
    have pin : c₀ (Old.pin n (p₀).tape k) = c₀ (Old.pin n y'.tape k) := p₁.bit k k₁
    have fee : ((p₀).tape.2.1.2 k).2.2.2.1.toNat = (y'.tape.2.1.2 k).2.2.2.1.toNat :=
      p₁.width k k₁
    rw [pin,area,fee]
  rw [l]
  exact Arc.Record.traced b.trace

end NR15.Radius

