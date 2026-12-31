import NR53.LapwingCycleRunState
import NR53.LapwingSelectiveIdle
import NR53.InitLabPeriodAdjustAttached
import NR53.InitLabPeriodArrivalEnd
import NR53.InitLabPeriodChosenPath

/-! One actual unit of clock motion can follow an exhausted search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}
open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}
open Ordinary Recovery.Extract Substitute.Pool Rack
variable [Fintype U] {D₁ : Family F (Fin n) U} {R₁ : Hubs D₁ G} {T₁ : Set G}
  {δ : ℝ} {p₁ : Recovery.Book.Solver F}
  {H N r t₀ : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₁ : G → Tagged F (Fin n) (Fin (m+n))}
  {board : Tableau F} {l : Answer} {opt : ℕ × ℕ × Bool}
  {g₁ : Fin n → Prop} {q₁ : Fin n → Fin n} {ι : ↥(chosen d l.2) → Fin n}
  {z₀ : Depot F} {τ₁ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
open NR53.Interval
variable {k₀ : ℕ} {e₀ : ↥(chosen d l.2) → Fin n} {v : Recovery.Extract.Readout F}
  {task : NR53.Interval.Request F} {machine : Stock.Engine F k₀ δ} {panel : Tableau F}
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound
variable {n₀ κ₀ : ℕ} {book : Ledger.Log F}
    {o : Ledger.Atlas F V₀ n₀ d m}
    {ι₀ : Fin n ↪ Fin n₀} {U₁ : V₀ → Act F n₀}
    {J₁ : Selection m} {Δ : Set (Fin n)} {head : Mem ℕ}
variable {img : Matrix (Fin n) (Fin n) F}
open scoped symmDiff
open Restitch 
variable {a₀ : Kit F} {marks ids : Mem Bool} {N₀ K₁ : ℕ}
  {Z E₀ V₁ J₂ : Selection m} {σ₁ : Stock.Ticket}
variable {kit₀ : Kit F} {z₁ : Turn F} {w₁ : ℕ}
variable {path : ℕ → Prices d h}

section
variable {L₀' : Prices d h}

set_option maxHeartbeats 1000000 in
theorem Operating.step
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (plus : ∀ j : ↥(chosen d l.2), L₀'.price j.val = L₀.price j.val + 1)
    (feas : Feasible K₀ costs L₀' J₀ (chosen d l.2))
    (sub : SubtreeEstimate δ) (machine : Stock.Engine F k₀ δ)
    (lt : z₁.within = true) :
    Operating o K₀ costs L₀' J₀ κ₀ l Z E₀ opt z₁.rested δ k₀ K₁ N₀ N rank H ∧
    Kit.Quota z₁.kit z₁.scale N := by
  obtain ⟨n,p,τ,root,ρ,prior,g,q,e,u⟩ := b.record
  have a : chosen d z₁.params.2.2.1.2 = chosen d l.2 := by rw [b.params]
  obtain ⟨v,t⟩ := Turn.AttachedTo.step (i:=0) (a:=z₁) (L':=L₀') u
    (by have := b.bounds.kp; omega) b.bounds.de sub machine
    (by rw [a]; exact plus) (by rw [a]; exact feas) lt
  exact ⟨⟨b.settings,b.params,b.marked,b.screen,b.bounds,b.reserve,b.cap,b.primed.rest,
    n,p,τ,root,ρ,prior,g,q,e,v⟩,t⟩

end

/-! The actual static adjustment preserves the search library and the archive, and changes only the live prices. -/
section
variable {L' : Prices d h} {Z₀ : Selection d} {f₀ : Mem ℕ}

theorem Operating.adjust
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (dec : ∀ j : ↥(chosen d l.2), L'.price j.val = L₀.price j.val - (f₀ j.val.val:ℤ))
    (feas : Feasible K₀ costs L' J₀ (chosen d l.2)) :
    Operating o K₀ costs L' J₀ κ₀ l Z E₀ opt (z₁.adjust f₀) δ k₀ K₁ N₀ N rank H := by
  obtain ⟨n,p,τ,root,ρ,prior,g,q,e,u⟩ := b.record
  have a : chosen d z₁.params.2.2.1.2 = chosen d l.2 := by rw [b.params]
  have t := u.adjust (f:=f₀) (L':=L') (by rw [b.params]) (by rw [a]; exact dec)
    (by rw [a]; exact feas)
  exact ⟨b.settings,b.params,b.marked,b.screen,b.bounds,b.reserve,b.cap,b.primed,
    n,p,τ,root,ρ,prior,g,q,e,t⟩

/-! Move only the designated singletons in the numerical tree, paying the common clock increment on the adjusted kit. -/
set_option maxHeartbeats 1000000 in
theorem Operating.move_subset
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (dec : ∀ j : ↥(chosen d l.2), f₀ j.val.val = if j.val ∈ Z₀ then 0 else 1)
    (base : Feasible K₀ costs L₀ J₀ (chosen d l.2))
    (plus : ∀ j : ↥(chosen d l.2), L'.price j.val = L₀.price j.val + if j.val ∈ Z₀ then 1 else 0)
    (feas : Feasible K₀ costs L' J₀ (chosen d l.2))
    (sub : SubtreeEstimate δ) (machine : Stock.Engine F k₀ δ) (lt : z₁.within = true) :
    Operating o K₀ costs L' J₀ κ₀ l Z E₀ opt (z₁.adjust f₀).rested δ k₀ K₁ N₀ N rank H ∧
    Kit.Quota (z₁.adjust f₀).kit z₁.scale N := by
  have a := b.adjust (f₀:=f₀) (by
    intro i
    rw [dec i]
    simp only [lowerIdle,i.property,true_and]
    by_cases t : i.val ∈ Z₀ <;> simp [t])
    (lowerIdle_feasible base Z₀ 1)
  have h₁ := lowerIdle_plus (L:=L₀) (L':=L') (chosen d l.2) Z₀ 1 (by simpa using plus)
  exact a.step (by simpa using h₁) feas sub machine lt

/-! A priced sequence reaches the first exhausted clock or successful gate test without supplying the true width as input. -/
theorem Operating.gate
    (b : Operating o K₀ costs L₀ J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (sub : SubtreeEstimate δ) (engine : Stock.Engine F k₀ δ) :
    arrival z₁.kit.sheet = false ↔ Exhausted K₀ costs L₀ J₀ (chosen d l.2) := by
  obtain ⟨n,p,τ,root,ρ,prior,g,q,e,u⟩ := b.record
  have t := u.exhausted (by have := b.bounds.kp; omega) b.bounds.de sub engine
  have a : chosen d z₁.params.2.2.1.2 = chosen d l.2 := by rw [b.params]
  rw [a] at t
  exact t

set_option maxHeartbeats 1200000 in
theorem Operating.travel {cut : ℕ}
    (b : Operating o K₀ costs (path 0) J₀ κ₀ l Z E₀ opt z₁ δ k₀ K₁ N₀ N rank H)
    (dec : ∀ j : ↥(chosen d l.2), f₀ j.val.val = if j.val ∈ Z₀ then 0 else 1)
    (plus : ∀ i < w₁, ∀ j : ↥(chosen d l.2),
      (path (i+1)).price j.val = (path i).price j.val + if j.val ∈ Z₀ then 1 else 0)
    (feas : ∀ i ≤ w₁, Feasible K₀ costs (path i) J₀ (chosen d l.2))
    (inside : ∀ i, 0 < i → i < w₁ → Exhausted K₀ costs (path i) J₀ (chosen d l.2))
    (finish : 0 < w₁ → Exhausted K₀ costs (path w₁) J₀ (chosen d l.2) → w₁ = cut)
    (le : w₁ ≤ cut) (zero : w₁ = 0 → cut = 0) (rows : d ≤ opt.1^12)
    (sub : SubtreeEstimate δ) (machine : Stock.Engine F k₀ δ) :
    Operating o K₀ costs (path (z₁.steps w₁)) J₀ κ₀ l Z E₀ opt (z₁.runChosen f₀ w₁)
      δ k₀ K₁ N₀ N rank H ∧ Turn.Passage z₁ f₀ cut w₁ N := by
  let P := fun i => Operating o K₀ costs (path i) J₀ κ₀ l Z E₀ opt (z₁.atChosen f₀ i)
    δ k₀ K₁ N₀ N rank H
  have u : z₁.scale = opt.1 := by
    change z₁.params.2.2.2.1 = opt.1
    rw [b.params]
  have p := b.bounds.positive
  refine Turn.passage_of P b (by rw [u]; exact p) ((pow_pos p 12).trans_le b.bounds.cap)
    le zero (by rw [u,b.params]; exact rows) ?_ ?_ ?_
  · intro i hi t op
    obtain ⟨e,h₀⟩ := Operating.move_subset op dec (feas i hi.le) (plus i hi)
      (feas (i+1) hi) sub machine t
    rw [Turn.scale_chosen] at h₀
    exact ⟨e,h₀⟩
  · intro i hi _ op t
    exact (Operating.gate op sub machine).mpr (inside i hi t)
  intro _ p₀ op t
  exact finish p₀ ((Operating.gate op sub machine).mp t)

end

end NR53.Branched.Rescan.Period
