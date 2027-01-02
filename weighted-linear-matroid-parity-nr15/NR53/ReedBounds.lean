import NR53.PeakJoin
import NR53.StrandLimit
import NR53.ReedFront

/-! Give each explicit opening one extra unit of work at the read rate. The root potential pays for this surcharge. -/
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
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand

section

def surcharge (c : w.ScanEnv) (d : Ids) := c.changes + d.1*c.speed

theorem renewal_floor (c : w.ScanEnv) : c.refresh ≤ c.changes :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) _

theorem count_floor (c : w.ScanEnv) :
    240*(c.events.1 + ratePairs n x + 1)*c.speed ≤ c.changes :=
  (Nat.le_add_left ..).trans c.renewal_floor

theorem physical_floor (c : w.ScanEnv) : c.speed ≤ c.changes :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < 240*(c.events.1 + ratePairs n x + 1))).trans
    c.count_floor

include y
theorem surcharge_plus (q : roots.1 ≤ w.openingRoots.card) :
    c.surcharge roots + y.dueSum*c.speed ≤ c.changes + w.dueSum*c.speed := by
  have u := (Nat.add_le_add_left q y.dueSum).trans (w.pay_roots y)
  rw [surcharge,Nat.add_assoc,← Nat.add_mul,Nat.add_comm roots.1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ u) _

theorem Scanned.request_floor (p : Scanned u s d₀ T t e j m l) :
    Reserve.Strand.bill (c.source s) ≤ c.changes :=
  (Nat.le_add_right ..).trans ((p.cover_cost y).trans c.renewal_floor)

end

/-! Compact root lists have no out-of-range slots. The entire deduplicated frontier fits the charge for changes and openings. -/
section

theorem roots_small (a : Log.Listed roots w.openingRoots)
    (h : roots.1 ≤ w.openingRoots.card) (v : Reserve.occurs roots k) : k < n := by
  have b : axes w.openingRoots ⊆ Log.Renew.ids roots := by
    intro i e
    obtain ⟨j,q,rfl⟩ := mem_image.mp e
    exact Cue.occurs_iff.mp ((a j).mp q)
  have z : Log.Renew.ids roots = axes w.openingRoots := by
    apply Eq.symm
    refine eq_of_subset_of_card_le b ?_
    rw [axes,card_image_of_injective _ Fin.val_injective]
    exact card_image_le.trans ((card_range _).le.trans h)
  obtain ⟨i,_,rfl⟩ := mem_image.mp (z ▸ Cue.occurs_iff.mp v : k ∈ axes w.openingRoots)
  exact i.isLt

include y
theorem Scanned.front_bound (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (q : roots.1 ≤ w.openingRoots.card) {b : ℕ} (h : hit (c.changesAt s roots) b) : b < n := by
  rcases (changes_hit ..).mp h with (u|u)|u
  · exact p.covers.bound b u
  · obtain ⟨i,_,rfl⟩ := (p.targets_at y r).mp u
    exact i.isLt
  exact roots_small a q u

theorem Scanned.front_charge (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (roots : Ids) :
    ((c.changesAt s roots).1.1+1)*c.speed ≤ c.surcharge roots := by
  have t : (c.changesAt s roots).1.1+1 ≤
      240*(c.events.1+ratePairs n x+1)+roots.1 := by
    have := p.front_size y r roots
    omega
  refine (Nat.mul_le_mul_right _ t).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_right c.count_floor _

end

end NR53.Front.Look.ScanEnv
