import GMP.Refresh.Display
import GMP.Refresh.Regular
import GMP.Panels.BagExchange
import GMP.Panels.VectorSupport

/-!
# A frozen panel after any completed batch

The bag gives the actual exchange, including the singleton positions
that have been spent so far. Its regularity suffices for the pivot.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Refresh GMP.Search GMP.Search.Ordered.Input
open UMP.HI Finset Matrix
open scoped symmDiff

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} (B : h.Bag)
    {y x z : h.Terminal} {u v : Node n m}

noncomputable def basisFlag := chosen (s ∆ B.proposal) B.free
noncomputable def activeAt := onTree (s ∆ B.proposal) B.free
noncomputable def current := panel G h.roots B.exchange.complete

theorem swap_iff (u : Node n m) :
    u ∈ B.U ↔ chosen s h.roots u ≠ B.basisFlag u := by
  rcases u with ⟨i,b⟩ | j | p
  · simp only [U,mem_union,h.original_real,singles,mem_image,Reverse.unitRow,
      Sum.inr_ne_inl, and_false,exists_false, or_false,basisFlag,chosen]
    by_cases u : i ∈ s <;> by_cases v : i ∈ B.proposal <;>
      simp [mem_symmDiff,u,v]
  · have spent : j ∈ B.spent → j ∈ h.roots := fun m => B.sub m
    by_cases a : j ∈ B.spent
    · simp [U,h.original_iff,singles,Reverse.unitRow,basisFlag,chosen,free,a,spent a]
    simp [U,h.original_iff,singles,Reverse.unitRow,basisFlag,chosen,free,a]
  simp [U,h.original_iff,singles,Reverse.unitRow,basisFlag,chosen]

theorem pivot : Swaps h.K0 B.current B.U :=
  (initial_frame h.initial).swaps (panel_frame B.exchange.subset B.exchange.complete) B.swap_iff

theorem regular_K : B.K.det ≠ 0 := B.pivot.regular

theorem spanning : Tour.Spanning (n+1) (2*m+n) (Tour.home G) B.activeAt :=
  (dictionary B.exchange.complete).spanning

variable {rot rank : ℕ → ℕ}

theorem lookup_entry (r : Tour.Realizes G B.activeAt rot rank)
    (row : B.basisFlag u = true) (col : B.basisFlag v = false) (g : Ground h.roots v) :
    B.current u v =
      Tour.coord rank (endsOf u false) (endsOf u true) (endsOf v false) (endsOf v true) :=
  displayed B.exchange.subset B.exchange.complete r row col g

theorem current_sym (u v : Node n m) : B.current u v = B.current v u :=
  (panel_frame B.exchange.subset B.exchange.complete).sym u v

theorem current_same (ab : B.basisFlag u = B.basisFlag v) : B.current u v = 0 :=
  (panel_frame B.exchange.subset B.exchange.complete).zero ab

end GMP.Panels.FrozenChart.Bag
