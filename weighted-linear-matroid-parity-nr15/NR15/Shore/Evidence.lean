import NR15.Shore.Advance
import NR15.Delta.Select
import NR15.Deposit.Final
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}


theorem typed (e : Receipt τ T c L J l₀ v d k z D) :
    Level.Sound n z := by
  obtain ⟨K,M,h,_⟩ := e.table
  have r : Level.count z ≤ n := (congrArg Prod.snd e.width).trans_le e.bound
  exact ⟨congrArg Prod.fst e.width,r,e.typed,e.measured.order,Bar.upper e.measured.order h r⟩

theorem typed_first {X : Type} [Fintype X] {g : Target F X n} {u₀ : Bank.Old F n}
    {b₀ : Bank.New F n} (e : Bank.Good g u₀ b₀) (m : Measured n k b₀.state) :
    Level.Sound n b₀.state := by
  obtain ⟨_,w⟩ := e.holds
  obtain ⟨_,q,_⟩ := w.table
  have r : Level.count b₀.state ≤ n := (congrArg Prod.snd w.width).trans_le w.bound
  exact ⟨congrArg Prod.fst w.width,r,q.typed,m.order,Bar.upper m.order (Leaflet.roots_from_level q) r⟩

theorem orderly_last (e : Receipt τ T c L J l₀ v d k z D) :
    Reel.Orderly n (pressed n z D).2.1 := by
  obtain ⟨_,_,_,b⟩ := replay_at e
  obtain ⟨_,w⟩ := b.kept
  exact Reel.orderly w.taped b.size

theorem picked (e : Twist Z d (selector n z D) cap) : Twist Z d (Bar.picking n z D) cap := by
  refine ⟨e.grid,?_,e.localAt⟩
  intro i
  unfold Line Bar.picking Bar.bounded
  rw [tab_in _ _ i.isLt]
  exact e.entries i


end NR15.Root.High.Logbook
