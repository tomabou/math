import NR53.ReedFront
import NR53.AxleEvery
import NR53.ChangeLookActive
import NR53.PeakProof
import NR53.BriarLists
import NR53.BriarLabel

/-! An unreported old active index is invisible to both the source and all posted columns. -/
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
open Matrix

include y in
theorem Scanned.pivot_signal (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) (e : ¬ Reserve.occurs (c.selected s) i.val)
    (b : w.childHub i = i) : ¬ y.res.full (w.afterHubs.ofAxis i) := by
  obtain ⟨_,q⟩ := p.buffer
  have z := w.registered_raw c.notices q.lists q.reached q.ready (show w.ReadyAt s.1.2.1 i from .inl a)
  have f : w.afterData.c i = 0 :=
    by_contra fun d => e (p.near_list (degree_pos (z.base (by rw [axis_dot];exact d))))
  have u (j) (h : d₀.L.used j) : (w.afterData.B *ᵥ d₀.L.v j) i = 0 :=
    by_contra fun d => e (p.near_list (degree_pos (z.used _ h (by rw [axis_dot];exact d))))
  obtain ⟨_,_,_,k⟩ := p.complete.1
  obtain ⟨E₀,g⟩ := visible_resolution w.afterHubs
  have r := (w.scan_closed c.ranked c.schedule E₀ k).1
  have d := w.next.root.lit
  have m := ((p.office_ok.rebase_ok d).shows r g).show_new d
  have v : ¬ E₀.full (w.afterHubs.ofAxis i) := by
    apply g
    · exact (congrArg w.afterData.c b).trans f
    · change w.afterHubs.Blocks univ w.afterData.c (w.afterData.B (w.childHub i))
      rw [b,r.exact_test]
      exact u
  intro t
  apply v
  apply (m.full i).mp
  have q' := (y.view.full i).mpr t
  change wideAt (guided (litData (hopBack x).1.1)) i.val = true at q'
  rw [← p.office_ok.publish_eq r g d] at q'
  exact q'

end

/-! Every moving child representative occurs among the sparse update candidates. -/
section

def movingHubs (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts) :=
  univ.filter fun i => w.childHub i = i ∧ y.guide.stage.pin i ≠ i

include y
theorem Scanned.caught_hub (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (z : Log.Listed roots w.openingRoots)
    (a : i ∈ movingHubs w y) : hit (c.changesAt s roots) i.val := by
  obtain ⟨b,h⟩ := (mem_filter.mp a).2
  have f : y.res.full (w.afterHubs.ofAxis i) :=
    by_contra fun g => h ((ite_eq_right g).trans b)
  have v : y.guide.active i := (y.guide.falling _).mp (.inl ⟨(y.guide.hot _).mpr f,h⟩)
  by_contra n
  have o := (p.frozen y r z n).mpr v
  exact p.pivot_signal y o (fun e => n ((changes_hit ..).mpr (.inl (.inl e)))) b f

theorem child_stage (i : Fin n) :
    y.guide.stage.pin (w.childHub i) = y.guide.stage.pin i :=
  y.guide.joined.mpr (congrArg y.guide.pin (w.afterHubs.own _))

theorem movingHubs_iff (i : Fin n) :
    i ∈ y.relabeled ↔ w.childHub i ∈ movingHubs w y := by
  have t : w.childHub (w.childHub i) = w.childHub i :=
    congrArg w.afterHubs.hub (w.afterHubs.own _)
  simp only [movingHubs,relabeled,mem_filter,mem_univ,true_and,t,child_stage y]
  exact ne_comm

end

/-! The addresses enumerated by the routing routine are precisely the moving roots. -/
section

def paths (c : w.ScanEnv) (s : Pause F) (roots : Ids) :=
  routes (c.drawer s) (c.changesAt s roots).1

include y in
theorem Scanned.paths_exact (p : Scanned u s d₀ T t e j m l)
    (q : c.chart = litData (hopBack x).1.1)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) :
    ListsAxes (c.paths s roots).2 (movingHubs w y) := by
  refine ⟨(gather_spec _ blank_exact _).1,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (routes _ _).2 k ↔ _
  rw [routes_hit]
  constructor
  · rintro ⟨e,v,h⟩
    let i : Fin n := ⟨k,p.front_bound y r a b e⟩
    have u : w.childHub i = i := Fin.ext ((pivotAt q s i).symm.trans v)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,u,fun z =>
      h ((p.stage_point y q r i).trans (congrArg Fin.val z))⟩,rfl⟩
  rintro ⟨i,v,rfl⟩
  obtain ⟨m,n⟩ := (mem_filter.mp v).2
  exact ⟨p.caught_hub y r a v,(pivotAt q s i).trans (congrArg Fin.val m),
    fun z => n (Fin.ext ((p.stage_point y q r i).symm.trans z))⟩

end

/-! One read of the child directory and two reads of the sparse routing table determine the next representative. -/
section

structure RoutesFor (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (b : Mem ℕ) (d : Reserve.Strand.Routes) : Prop where
  list : ListsAxes d.2 (movingHubs w y)
  source : ∀ i : Fin n, b i.val = (w.childHub i).val
  target : ∀ i : Fin n, Reserve.Strand.host b d i.val = (y.guide.stage.pin i).val

include y in
theorem Scanned.routes_for (p : Scanned u s d₀ T t e j m l)
    (q : c.chart = litData (hopBack x).1.1)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) :
    RoutesFor w y c.chart.2.1 (c.paths s roots) := by
  have z := p.paths_exact y q r a b
  have v : ∀ i : Fin n, c.chart.2.1 i.val = (w.childHub i).val := pivotAt q s
  refine ⟨z,v,fun i => ?_⟩
  rw [Reserve.Strand.host,v,routeHub]
  split
  next e =>
    exact (routes_value _ _ _ ((z.1.2 _).mp e)).trans ((p.stage_point y q r _).trans
      (congrArg Fin.val (child_stage y i)))
  next e =>
    have u := mt (z.bit _).mpr e
    have t := mt (movingHubs_iff y i).mp u
    exact congrArg Fin.val (by_contra fun h => t (mem_filter.mpr ⟨mem_univ _,h⟩))

end

end NR53.Front.Look.ScanEnv
