import Rank2.Internal.SackViolation

/-! A marked atomic instance without a center can vanish only if
its interaction graph is prime. This theorem concerns vanishing
alone and uses no numerical witness solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live)
open Transfer Pencil Bundle
variable {m n : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {W : Cells m K} {f : Fin m → Fin m} {σ τ : Fin n → Fin m}
    {p : Fin m → Fin m} {d : Bool}
    {i j : Fin n} {x y z r u t v k l : Fin m}

theorem roots (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hc : Cut.Linked (Cut.system hl ha) Set.univ) (hr : Cut.Roots (Rect.normal a C b) x y r) :
    Bag.Roots (Edge (Rect.normal a C b)) x y r := by
  have hg : Bag.Graph (Edge (Rect.normal a C b)) := Bag.graph_of_linked hc
  have he : x ≠ y := by
    intro h
    subst y
    exact hr.xdef (by simp [defect,delta])
  have hf := hl.framed ha
  have hn : ¬ Edge (Rect.normal a C b) x y := fun e =>
    hr.xdef (hf.edge_equal hl rfl rfl (by rw [hf.hit C rfl rfl]; exact e))
  exact ⟨hg,hr.xedge,hr.yedge,he,Bag.of_breach hg hr.xedge hr.yedge hn hr.exposed⟩

theorem slots (T : Set (Fin m)) : ∃ n, ∃ σ : Fin n → Fin m, Cut.Slots T σ := by
  classical
  let e := (Fintype.equivFin T).symm
  refine ⟨_,fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),?_⟩
  ext u
  constructor
  · rintro ⟨i,-,rfl⟩; exact (e i).property
  intro hu
  exact ⟨e.symm ⟨u,hu⟩,trivial,by simp⟩

theorem cluster (hr : Bag.Roots (Edge W) x y r) :
    ∃ f, Bag.Cluster (Edge W) x y r f := by
  let o : Fin m := ⟨0,by have := r.isLt; omega⟩
  obtain ⟨f,_,hf⟩ := Bag.pack_ok (zero := o) (none : Gauge ℚ) rfl hr
  exact ⟨f,hf⟩

theorem of_cluster (hc : Bag.Cluster (Edge W) x y r f)
    (hs : Cut.Slots (Bag.heads f) σ) : Frame W f σ :=
  ⟨hc.roots.graph,hc.toPartition,hs,hc.prime (hc.toPartition.rep hs.inj hs.covers)⟩

theorem Frame.rigid (h : Frame W f σ)
    (hd : Cut.Marked (view W σ)) (hs : Silent (clean (view W σ)) (Support.all n)) :
    Rigid (clean (view W σ)) :=
  ⟨hs,by rw [Exchange.clean_edge]; exact h.prime,(Plain.marked _).mpr hd⟩

theorem Frame.mark (h : Frame W f σ) (hx : f x = x) (hy : f y = y)
    (he : defect W x y ≠ 0) : Cut.Marked (view W σ) := by
  refine ⟨h.rep.at x,h.rep.at y,?_⟩
  change defect W (σ (h.rep.at x)) (σ (h.rep.at y)) ≠ 0
  rwa [h.vertex hx,h.vertex hy]

theorem frozen_root (hv : Expose.Reveal) : Plain.FrozenRoot := by
  intro m K _ a b C x y r h hq hr
  have hl := h.zero.local_conditions
  have ha := h.active
  obtain ⟨f,hc⟩ := cluster (roots hl ha h.linked hr)
  obtain ⟨n,σ,hs⟩ := slots (Bag.heads f)
  have hg := of_cluster hc hs
  obtain ⟨p,hp⟩ := hg.pivots
  have hw := Cut.alternates hl ha
  have hu := hg.rigid (hg.mark hc.xmem hc.ymem hr.xdef) (sub_silent h.zero ha σ)
  have he := hg.pairs_of_four hp hw (fun _ _ _ _ _ =>
    ⟨hu, sub_silent h.zero ha _, sub_silent h.zero ha _, sub_silent h.zero ha _⟩)
  rw [Exchange.clean_edge]
  by_contra hn
  obtain ⟨u,t,k,l,hb⟩ := hg.failed hp hw h.atomic hn he
  exact hb.no_quiet hg hp hv h.zero ha hq

theorem prime (hv : Expose.Reveal) (hp : Expose.Preserve) (hg : Expose.Generic)
    (hm : 5 ≤ m) (hz : Vanishes a C b (Support.all m) 0)
    (ha : Active a b (Support.all m))
    (ht : Cut.Atomic (Cut.system hz.local_conditions ha) Set.univ)
    (hc : Cut.Linked (Cut.system hz.local_conditions ha) Set.univ)
    (hn : Cut.NoCenter (Rect.normal a C b)) (hd : Cut.Marked (Rect.normal a C b)) :
    Naji.Prime (Edge (Rect.normal a C b)) := by
  have h : Plain.Core a C b := ⟨hm,hz,ha,ht,hc,hd,Plain.noStar hz.local_conditions ha hc hn⟩
  rw [←Exchange.clean_edge]
  exact (h.rigid hp hg (frozen_root hv)).prime

end Rank2.Internal.Sack
