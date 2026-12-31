import NR53.PetrelResult
import NR53.RollGrowth

/-! The persistent part of a controller consists only of tables, scalar clocks and the live order tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ζ : Pocket F} {raw : Mem (Pile F)} {z₀ : Layers} {bs : Borders.Lines}
  {order₉ : Bins} {r₆ : Filled F} {read : Peek F}
  {D₆ M₉ A₉ B₉ L₉ C₉ K₉ : ℕ} {x₀ : Cabinet F}
variable {clock₀ : PriceClock} {r₈ : PinnedOut F} {E₉ : ℕ}
variable {s₉ : TimedOut F} {p₉₀ : GroupPanel F}
variable {ρ₀ : Fin n → ℕ} {level₀ steps₀ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {r₉ : ControlOut F}

abbrev Continuation (F : Type) := (Log.Book × Mem ℕ) × (Layers × Bins) ×
    SavedState × Mem ℕ × PriceClock × GroupPanel F

def extractNext (o : ControlOut F) : Continuation F :=
  let r := o.1.1.1
  (((newIndex o.1.1).2,r.1.2.2.2),(r.1.2.1,r.2),o.1.1.2,nextKeys o.1.1,o.1.2,o.2)

def scopeOf (v : Continuation F) : PriceIndex := (v.2.1.1.1,v.1.1)

structure Carries (w : Look R x P) (J : ℕ) (base : Mem ℕ)
    (ρ : Fin n → ℕ) (T : Finset ℕ) (v : Continuation F) : Prop where
  ranked : Ranked w.guide ρ
  schedule : ∃ Z, w.Timetable ρ Z
  inj : Function.Injective ρ
  timed : ∃ r, w.Ranks ρ r
  file : Log.Shows J T v.1.1 w.dye w.ranksIn ρ
  tips : w.HeadsAt ρ v.1.2
  regime : Regime w v.2.1.1
  bins : Companions n v.2.1.1.1.1 v.2.1.2
  peaks : StoredPeaks w ρ base v.2.2.1.1 v.2.2.1.2.2 v.2.1.1.1.1 v.2.2.1.2.1
  keys : v.2.2.2.1 = x.1.1.1.1.2.1
  prices : Quoted x n (scopeOf v) v.2.2.2.2.1
  panel : PanelFor w (scopeOf v) v.2.2.2.2.2

/-! Recover all inductive witnesses and the bound on unused slots from the output of the paid event. -/
section

def slotSafe (J steps : ℕ) (n : ℕ) (v : Continuation F) :=
  runway n v.1.1.1.2 steps ≤ OrderTree.limit J

def Progress (c : w.ScanEnv) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (C M K A B D E steps : ℕ) (o : ControlOut F × ℕ) :=
  ∃ v T, Carries y c.height c.base (w.nextOrder y v) T (extractNext o.1) ∧
    slotSafe c.height steps n (extractNext o.1) ∧
    o.2 + occupied y c.β c.height c.speed C M A B D E (w.nextOrder y v) T ≤
      occupied w c.β c.height c.speed C M A B D E c.ρ c.allocated + K*c.changes ∧
    ∃ v₁ b k, w.Entire c.ρ c.Z n v₁ v b k

set_option maxHeartbeats 1800000 in
include y in
theorem ControlResult.progress (d : ControlResult h y C M₉ K A₉ B₉ C₉ K₉ (r₉,τ))
    (hx : c.chart = litData (hopBack x).1.1)
    (slots : runway n c.tree.1.2 (steps₀+1) ≤ OrderTree.limit c.height) :
    Progress c y C M₉ K A₉ B₉ C₉ K₉ steps₀ (r₉,τ) := by
  obtain ⟨⟨⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p,G,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩,a₁⟩,a₂,_⟩ := d
  obtain ⟨T₁,f,d₁,bill⟩ := G
  obtain ⟨inj,rank,timed,scheduled,_⟩ := p.ranking y
  have u₉ := congrArg (fun a : Front.Data F => a.2.1) hx
  have e' : nextKeys r₉.1.1 = (hopBack x).1.1.1.1.2.1 :=
    O₀.trans u₉
  refine ⟨v₀,T₁,⟨rank,scheduled,inj,⟨_,timed⟩,f,H₀,U,P₀,S₀,e',a₁,a₂⟩,?_,bill,p.complete.1⟩
  have bound := p.extend y (le_refl (c.tree.1.2+4*n))
  exact (runway_next (d₁.le.trans bound)).trans slots

end

end NR53.Front.Look.ScanEnv
