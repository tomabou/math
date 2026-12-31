import Rank2.Internal.Sack

/-! Four representative tests suffice to check each live pair, even
when the usual pivot belongs to the class whose member is exchanged. -/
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
    {i j k : Fin n} {x y z r u t v l : Fin m}

theorem on_rep (p : Bag.Partition (Edge W) f) (g : Bag.Graph (Edge W))
    (q : Bag.Rep (Edge W) f σ)
    (ht : Live (Edge W) f t) (hu : f u ≠ f t)
    (hi : σ i = u) (hj : σ j = x) (hk : σ k = z) (hz : f z = f t)
    (e : Edge W x z)
    (hw : Rigid (clean (view W σ)))
    (hn : Silent (clean (view W (replace f σ t))) (Support.all n)) :
    Cut.FitsCells W x z u t := by
  subst x; subst z; subst u
  have he : f (σ j) ≠ f t := fun g' =>
    g.ne e (congrArg σ (q.inj (g'.trans hz.symm)))
  have hh := swap p g q ht hw hn
  have ha : q.at t = k := q.inj ((q.value t).trans hz.symm)
  rw [ha] at hh
  have eq := hh.form (i := i) (j := j) (fun c => hu (c.symm ▸ hz)) e
  rw [Cut.fits_cells]
  simp only [view,away hu,away he,self hz] at eq
  exact eq

structure Four (W : Cells m K) (f : Fin m → Fin m) (σ : Fin n → Fin m) (u t : Fin m) : Prop where
  base : Rigid (clean (view W σ))
  row : Silent (clean (view W (replace f σ u))) (Support.all n)
  col : Silent (clean (view W (replace f σ t))) (Support.all n)
  both : Silent (clean (view W (replace f (replace f σ u) t))) (Support.all n)

theorem Four.live (h : Frame W f σ) (q : Four W f σ u t)
    (hu : Live (Edge W) f u) (ht : Live (Edge W) f t)
    (e : f u ≠ f t) (hx : f x = x) (ex : Edge W x (f t)) (hw : Cut.Alternates W) :
    Cut.FitsCells W x (f t) u t := by
  obtain ⟨y,hy,ey,ne⟩ := h.other e
  have hr := (graph_of_replacement h.part h.graph h.rep hu).1
  have hv := (swap h.part h.graph h.rep hu q.base q.row).match_.rigid
  have h₁ : (Cut.web W hw).Fits y (f t) u t := by
    refine on_rep (j := h.rep.at y) (k := h.rep.at t) h.part h.graph hr ht e
      (self (h.rep.value u)) ?_ ?_ (h.part.stable _) ey hv q.both
    · exact (away (show f (σ (h.rep.at y)) ≠ f u by rw [h.rep.value,hy]; exact ne)).trans
        (h.vertex hy)
    exact (away (show f (σ (h.rep.at t)) ≠ f u by rw [h.rep.value]; exact e.symm)).trans
      (h.val t)
  have h₂ : (Cut.web W hw).Fits y (f t) x t := by
    have e' : f x ≠ f t := by rw [hx]; exact h.graph.ne ex
    exact on_rep h.part h.graph h.rep ht e' (h.vertex hx) (h.vertex hy) (h.val t)
      (h.part.stable _) ey q.base q.col
  exact h₁.extend h₂ (Cut.Web.fits_col ex u)

theorem Four.dot (h : Frame W f σ) (q : Four W f σ u t)
    (hu : Live (Edge W) f u) (ht : Live (Edge W) f t) :
    Rigid (clean (view W (replace f (replace f σ u) t))) := by
  have hr := (graph_of_replacement h.part h.graph h.rep hu).1
  have hv := (swap h.part h.graph h.rep hu q.base q.row).match_.rigid
  exact (swap h.part h.graph hr ht hv q.both).match_.rigid

end Rank2.Internal.Sack
