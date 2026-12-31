import Rank2.Internal.SackWeights

/-! Complete numerical specialization of a larger candidate bag uses
only identities of bounded degree. No choice of a formal valuation or
leading coefficient is required by the computing procedure. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live Graph Side Cluster Rep Partition induce tie heads)
open Set
variable {m n r : ℕ} {K : Type} [Field K]
    {W Z : Cells m K} {f g h : Fin m → Fin m} {σ : Fin r → Fin m} {τ : Fin n → Fin m}
    {x y z u v k l : Fin m} {a b c i j : Fin n}
    {E E' : Fin m → Fin m → Prop}

variable {I : Type} {Y : I → Cells m K} {t : Fin m} {p : Fin m → Fin m}

theorem radial_clean (W : Cells m K) (g : Fin m → Fin m) :
    Radial (clean W) g ↔ Radial W g := by
  simp [Radial,H]

theorem viewing (h : Pulse.Includes (clean W) (clean Z)) :
    ∀ i j, Edge W i j → Edge Z i j := by
  intro i j e
  exact (Plain.clean_edge _ _ _).mp (h.edge ((Plain.clean_edge _ _ _).mpr e))

theorem graph_clean (W : Cells m K) (h : Graph (Edge W)) :
    Graph (Edge (clean W)) := by rw [Exchange.clean_edge]; exact h

structure Passed (W : Cells m K) (g : Fin m → Fin m) (σ : Fin r → Fin m) : Prop where
  rigid : Rigid (clean (view W σ))
  border : Radial W g

theorem Frame.pass (h : Frame W g σ) (q : Rigid (clean (view W σ)))
    (hp : Pivots W g p) (hr : Pairs W g p) : Passed W g σ :=
  ⟨q,hr.radial h.part h.graph hp⟩

theorem recover (q : Cluster (Edge W) x y z f) (t : Rep (Edge W) f τ)
    (hn : Centers (Edge W) g τ) (hs : Cut.Slots (heads g) σ)
    (eq : Equal (clean W) (fun s => clean (Y s))) (a : I)
    (ht : Kept (view W τ) (view (Y a) τ))
    (h₀ : Pulse.Includes (clean W) (clean (Y a)))
    (h₁ : ∀ s, Pulse.Includes (clean (Y a)) (clean (Y s)))
    (h₂ : ∀ s, Passed (Y s) g σ) :
    Radial (Y a) f := by
  have old := (radial_clean W g).mp
    (eq.split (fun s => (radial_clean _ _).mpr (h₂ s).border))
  have hp := old.orig q.roots.graph hn
  have hr := hp.rep hs.inj hs.covers
  obtain ⟨ρ,hρ⟩ := hn.lift hs
  have hc := (carries ht).trim hρ
  have geom : Graph (Edge (view (clean W) σ)) :=
    graph_clean (view W σ) (contracted hp q.roots.graph hr)
  have slope := hc.slope geom (h₂ a).rigid (view_includes σ h₀)
    (eq.view' σ) (fun s => view_includes σ (h₁ s)) (fun s => (h₂ s).rigid)
  have p : Naji.Prime (induce (Edge W) σ) := by
    change Naji.Prime (Edge (view W σ))
    rw [←view_same σ slope.same,←Exchange.clean_edge]
    exact (h₂ a).rigid.prime
  have back := same_partition q t hn hs hp p
  intro i j u v e hu hv
  exact (h₂ a).border ((back _ _).mpr e) (mt (back _ _).mp hu) (mt (back _ _).mp hv)

theorem Break.impossible (hb : Break W f p u t k l) (h : Frame W f τ)
    (hp : Pivots W f p) (hr : Radial Z f)
    (he : H Z u t * H Z (p (f t)) (f t) ≠ H Z u (f t) * H Z (p (f t)) t) :
    False := by
  exact he (hr (h.part.stable t).symm hb.out (by
    rw [(hp _).1]; exact h.graph.ne (hp.edge h.part _)))

theorem enlarged_mark {Y' : Cells m K} (ht : Kept (view W τ) (view Z τ)) (hs : Cut.Slots (heads g) σ)
    (hn : Centers (Edge W) g τ) (hi : Pulse.Includes (clean W) (clean Y')) :
    Cut.Marked (view Y' σ) := by
  obtain ⟨ρ,e⟩ := hn.lift hs
  obtain ⟨i,j,h⟩ := (Plain.marked _).mp ht.origin.marked
  have hu := hi.gap (i := τ i) (j := τ j) (by rw [Plain.clean_gap]; exact h)
  rw [Plain.clean_gap] at hu
  refine ⟨ρ i,ρ j,?_⟩
  change defect Y' (σ (ρ i)) (σ (ρ j)) ≠ 0
  rwa [show σ (ρ i) = τ i from congrFun e _,show σ (ρ j) = τ j from congrFun e _]

end Rank2.Internal.Sack
