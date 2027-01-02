import NR53.RollGrowth
import NR53.CueValid
import NR53.BundleWalkerArithmetic
import NR53.StrandDelivered

/-! Absorb order queries and component navigation in the speed already used for sparse scanning. -/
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
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}

section
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

def refresh (c : w.ScanEnv) := x.1.1.1.1.1.2 + 240*(c.events.1+ratePairs n x+1)*c.speed

theorem access_room (c : w.ScanEnv) :
    access c.height+c.β+1 ≤ c.speed ∧ perInsert c.height ≤ c.speed := by
  unfold speed rate explicitRate
  omega

theorem refresh_room {a b f d R r m s t : ℕ}
    (u : a ≤ 6*d+12*R) (v : b ≤ 4*d+12*R) (j : f ≤ a)
    (g : r ≤ s) (w : t ≤ s) :
    m + (d+b+2*a+1)*r + 16*(f+1)*t ≤ m + 240*(d+R+1)*s := by
  rw [add_assoc]
  apply Nat.add_le_add_left
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ g) (Nat.mul_le_mul_left _ w)).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end

/-! Pay the physical selector, the component computations and both order edits from one bound. -/
section
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

include y in
theorem Scanned.cover_cost (p : Scanned u s d₀ T t e j m l) :
    Reserve.Strand.bill (c.source s) + Cue.charge (depthOf s) (c.selected s).1 ≤
      c.refresh := by
  have v : access (depthOf s)+c.β+1 ≤ c.speed ∧ perInsert (depthOf s) ≤ c.speed := by
    rw [p.depth]
    exact access_room c
  apply refresh_room (p.short y) _ (Cue.restrict_size ..) v.1 v.2
  apply (expand_cost ((Reserve.seed_more ..).trans p.complete.2.2.2)).trans
  have h := p.fans y
  unfold lastMass at h
  change _ ≤ 4*c.events.1 + 12*ratePairs n x
  omega

end

end NR53.Front.Look.ScanEnv
