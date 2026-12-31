import NR53.CueValid

/-! Budget permanent slots across any number of scans, including the cleanup at the end of each scan. -/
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
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

theorem Scanned.growth (p : Scanned u s d₀ T t e j m l) :
    (fileOf s).1.2 ≤ c.tree.1.2 + 3*n := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := p.history
  exact h.allocated_le

theorem Scanned.depth (p : Scanned u s d₀ T t e j m l) : depthOf s = c.height :=
  p.complete.2.2.1

theorem Scanned.extend (p : Scanned u s d₀ T t e j m l)
    (g : c.tree.1.2 + 4*n ≤ b) : (fileOf s).1.2 + #(extrasOf y d₀) ≤ b := by
  have z := p.growth
  have h : #(extrasOf y d₀) ≤ n := by
    simpa using card_le_univ (extrasOf y d₀)
  omega

def runway (n b k : ℕ) := b + 4*n*k + 3*n + 1

theorem runway_next {t t' : ℕ} (b : t' ≤ t + 4*n) :
    runway n t' k ≤ runway n t (k+1) := by
  unfold runway
  rw [mul_add,mul_one]
  omega

theorem runway_base {n b k : ℕ} (r : runway n b k ≤ t) : b+3*n < t := by
  unfold runway at r
  omega

theorem runway_use {n b k : ℕ} (r : runway n b (k+1) ≤ t) : b+4*n ≤ t := by
  unfold runway at r
  rw [mul_add,mul_one] at r
  omega

end NR53.Front.Look.ScanEnv
