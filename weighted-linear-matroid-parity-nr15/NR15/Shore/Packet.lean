import NR15.Shore.Voted
import NR15.Shore.Retain
import NR15.Root.HiClean
import NR15.Wind.Sequence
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



variable (e : Receipt τ T c L J l₀ v d k z D)
include e

theorem rows_at :
    Registry n z (slips z) ∧ Sorted n (slips z) ∧
    ∃ α, Archived (Branched.layout τ) α (evalAt n z.1.1.1.2) D false (slips z) := by
  obtain ⟨K,M,u,b,h⟩ := e.table
  have q : (Repair.printed z).1.1 = n := congrArg Prod.fst e.width
  have r := (e.books.ready q e.typed u e.separate).1
  change Collect.Rapid.Good (Repair.printed z).1.1 (Roll.layer z) at r
  rw [q] at r
  obtain ⟨α,a⟩ := detach q e.typed u e.separate e.leaf e.aligned_colors b
  have y := a.archived u e.separate e.typed h b e.aligned_colors e.twin
  obtain ⟨_,_,_,g,_⟩ := a.saved
  have p := Cedar.legal g a.size
  have s : Sorted n (slips z) := Canopy.collected (z:=Roll.layer z) q
  refine ⟨⟨(Pine.fromSorted (Z:=Set.univ) (p.valid s)).1,?_⟩,s,α,?_⟩
  · intro i
    refine (Cedar.extracted r i).trans ?_
    change path (piles n z i) ((Repair.printed z).2.1 i.val) = _
    rfl
  exact y

theorem stripped :
    readable n (prior n z D).1 = NR53.Repair.transport (changeOf τ D (slips z)) (readable n D) ∧
    Reduce.Peel.Trace n (slips z) (prior n z D).2 := by
  obtain ⟨K,M,u,b,h⟩ := e.table
  obtain ⟨α,a⟩ := detach (congrArg Prod.fst e.width) e.typed u e.separate e.leaf e.aligned_colors b
  have v := Middle.strip a e.holds e.twin
  exact ⟨v.2.2.1,v.2.2.2.1⟩


end NR15.Root.High.Logbook
