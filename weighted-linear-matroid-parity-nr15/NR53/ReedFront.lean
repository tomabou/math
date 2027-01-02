import NR53.GustList
import NR53.CueNearby
import NR53.PeakProof
import NR53.LadderEnds
import NR53.ProjectIdentity
import NR53.ReedList
import NR53.BundleInitStart

/-! The existing sparse frontier covers all positive-degree coordinates and every newly posted coordinate. -/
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

theorem Scanned.near_list (p : Scanned u s d₀ T t e j m l)
    (a : 0 < Reserve.degree s.1.2.1 (i.val+1)) :
    Reserve.occurs (c.selected s) i.val := by
  obtain ⟨z,_,_,_,_,_,_,_,q,_⟩ := p.history
  exact Cue.restrict_occurs.mpr ⟨nearby_listed n (z.support.trans q.index) i a,i.isLt⟩

theorem Scanned.new_post (p : Scanned u s d₀ T t e j m l)
    (a : d₀.L.used i) (b : ¬w.guide.active i) :
    Reserve.occurs (c.selected s) i.val := by
  obtain ⟨_,q⟩ := p.buffer
  have v := (q.ready i a).resolve_left b
  exact p.near_list (degree_pos (v 0 (by unfold Reserve.count;split <;> omega)).1)

theorem Scanned.silent (p : Scanned u s d₀ T t e j m l)
    (moving : w.guide.active i) (e : ¬Reserve.occurs (c.selected s) i.val) :
    SilentAt d₀.M i ∧ (d₀.L.used i → d₀.L.v i = Skew.axis F i) := by
  obtain ⟨_,q⟩ := p.buffer
  have f : w.ReadyAt s.1.2.1 i := .inl moving
  have z := w.registered_raw c.notices q.lists q.reached q.ready f
  apply q.reached.silent_at
  · exact by_contra fun d => e (p.near_list
      (degree_pos (z.base (by rw [axis_dot];exact d))))
  intro j l
  exact by_contra fun d => e (p.near_list
    (degree_pos (z.used j l (by rw [axis_dot];exact d))))

include y in
theorem Scanned.added (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β)
    (a : y.guide.active i) (b : ¬w.guide.active i) :
    Reserve.occurs (c.selected s) i.val ∨ Reserve.occurs (c.targets s) i.val := by
  by_cases u : i ∈ extrasOf y d₀
  · exact .inr ((p.targets_at y r).mpr ⟨i,u,rfl⟩)
  have d := (stay_iff y).mpr ⟨a,mt (extra_iff y).mpr u⟩
  exact .inl (p.new_post (mem_filter.mp (p.stays y d)).2 b)

end

/-! Every active axis outside the opened blocks has a nonzero coefficient in some final posted vector. -/
section

theorem Scanned.nonzero_of_old (p : Scanned u s d₀ T t e j m l)
    (h : w.guide.active i) (o : ¬w.opening (w.parts.ofAxis i)) :
    ∃ b, d₀.L.used b ∧ d₀.L.v b i ≠ 0 := by
  obtain ⟨a,_,_,q⟩ := p.complete.1
  have z := (w.state_at c.ranked c.schedule c.V q.stops).1
  obtain ⟨b,r,d⟩ := (w.cut_window c.schedule z q.stops.done).represents h (q.last i h)
  obtain ⟨u,g,_⟩ := q.rest.kept r
  rw [w.former h o] at d
  exact ⟨b,u,by rwa [g]⟩

include y in
theorem Scanned.active_of_silent (p : Scanned u s d₀ T t e j m l)
    (v : SilentAt d₀.M i) (a : d₀.L.used d) (b : d₀.L.v d i ≠ 0) : y.guide.active i := by
  obtain ⟨_,_,_,q⟩ := p.complete.1
  let U := (w.scan_closed c.ranked c.schedule y.res q).1
  by_contra z
  obtain ⟨f,g,_⟩ := y.guide.extra ((w.scan_sealed c.ranked c.schedule y q).space _ a) b z
  have r : (d₀.M (w.afterHubs.ofAxis i)).live := by
    rw [U.inner _ a _ b]
    exact (U.permits _ a).1
  obtain ⟨c₁,d₁,s₁⟩ := U.scale r f
  have n : y.res.row (w.afterHubs.ofAxis i) i ≠ 0 := by
    have e : y.res.row (w.afterHubs.ofAxis i) (y.guide.point i) ≠ 0 := y.guide.atPin f
    rwa [g] at e
  have t : w.afterHubs.line d₀.M (w.afterHubs.ofAxis i) i ≠ 0 := by
    rw [s₁,Pi.smul_apply]
    exact mul_ne_zero d₁ n
  exact t (by simp [Skew.Hubs.line,Skew.slice,v _])

end

/-! An old active coordinate can disappear only at an opening root or at a listed contact. -/
section

include y
theorem Scanned.old_survives (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) (o : ¬w.opening (w.parts.ofAxis i))
    (e : ¬Reserve.occurs (c.selected s) i.val) : y.guide.active i := by
  obtain ⟨j,b,d⟩ := p.nonzero_of_old a o
  exact p.active_of_silent y (p.silent a e).1 b d

theorem Scanned.lost (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) (b : ¬y.guide.active i) :
    Reserve.occurs (c.selected s) i.val ∨ i ∈ w.openingRoots := by
  by_cases o : w.opening (w.parts.ofAxis i)
  · exact .inr (mem_filter.mpr ⟨mem_univ i,o,w.returns.sole o a⟩)
  exact .inl (by_contra (fun e => b (p.old_survives y a o e)))

theorem Scanned.away (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β)
    (q : ¬Reserve.occurs (c.selected s) i.val) (b : ¬Reserve.occurs (c.targets s) i.val)
    (o : i ∉ w.openingRoots) : w.guide.active i ↔ y.guide.active i :=
  ⟨fun a => by_contra fun d => o ((p.lost y a d).resolve_left q),
   fun a => by_contra fun d => b ((p.added y r a d).resolve_left q)⟩

end

/-! An actual list of all activation changes. Coordinates outside it need no activation test. -/
section

def changesAt (c : w.ScanEnv) (s : Pause F) (roots : Ids) :=
  union3 (c.selected s) (c.poolAt s).2.1 roots

theorem simple_changes (c : w.ScanEnv) (s : Pause F) (roots : Ids) :
    Reserve.Exact (c.changesAt s roots) := union3_exact ..

theorem changes_hit (c : w.ScanEnv) (s : Pause F) (roots : Ids) (k : ℕ) :
    hit (c.changesAt s roots) k ↔
      (Reserve.occurs (c.selected s) k ∨ Reserve.occurs (c.targets s) k) ∨ Reserve.occurs roots k := by
  rw [changesAt,union3_hit,targets,once_occurs,Cue.occurs_iff (d:=(c.poolAt s).2.1)]

include y
theorem Scanned.frozen (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (z : Log.Listed roots w.openingRoots)
    (e : ¬hit (c.changesAt s roots) i.val) : w.guide.active i ↔ y.guide.active i := by
  rw [changes_hit] at e
  exact p.away y r (fun h => e (.inl (.inl h))) (fun h => e (.inl (.inr h)))
    (fun h => e (.inr ((z i).mp h)))

theorem Scanned.front_size (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (roots : Ids) :
    (c.changesAt s roots).1.1 ≤ 12*c.events.1+24*ratePairs n x+roots.1 := by
  have a : (c.selected s).1 ≤ 6*c.events.1+12*ratePairs n x :=
    (Cue.restrict_size ..).trans (p.short y)
  have b := p.target_length y r
  exact (union3_bound ..).trans (by omega)

end

end NR53.Front.Look.ScanEnv
