import GMP.Panels.Decoder.Marker
import GMP.Panels.Decoder.Routing

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


variable {F : Forest P.D} {s : Store}

theorem determined (R : Rep F s) (null : P.Kernel u)
    (no : ∀ i, P.eligible F i → P.marker u i = 0) : u = 0 := by
  have base_off (i) (hi : P.tree i = true) : u i = 0 := by
    have e := P.on_base u i
    rw [base,ite_eq_left hi,grad,P.constant_from_markers F null no (P.verticesT i).1,
      P.constant_from_markers F null no (P.verticesT i).2,add_zero] at e
    exact e.symm
  apply flow_unique R _ (P.null_criterion.mp null).1
  intro i off
  cases b : P.tree i
  · have active : P.eligible F i := by simp [eligible,b,off]
    simpa [marker,b] using no i active
  exact base_off i b

theorem coincides (R : Rep F s) (l : P.Sol f c u) (r : P.Sol f c t)
    (same : ∀ i, P.eligible F i → P.marker u i = P.marker t i) : u = t := by
  have eq := P.determined R (P.differ l r) (fun i m => by
    rw [P.marker_add,same i m,add_same_zero])
  funext i
  exact (add_zero_iff _ _).mp (congrFun eq i)

theorem joined (R : Rep F s) (rows : Potential F (P.chord f) a)
    (cols : Flow F (demand P.T f) t)
    (feasible : P.Sol f 1 u) : P.Sol f 1 (grad P.T a + t) := by
  obtain ⟨feas1,feas2⟩ := P.solving.mp feasible
  have row := routed_gradient rows feas2
  have col := route F cols feas1
  have same : P.base (grad P.T a + t) = grad P.T a := by
    funext i
    cases e : P.tree i
    · simp [base,e,grad_self (P.dropT i e)]
    simp [base,e,cols.1 i (off_forest R (P.dropD i e))]
  apply P.solving.mpr
  refine ⟨?_,(P.gradient_match same).trans row⟩
  rw [← col,← P.drop_right,← P.drop_right t]
  congr 1
  funext i
  cases e : P.tree i
  · simp [chord,e,grad_self (P.dropT i e)]
  simp [chord,e]


end Fragment
end GMP.Panels.Decoder

