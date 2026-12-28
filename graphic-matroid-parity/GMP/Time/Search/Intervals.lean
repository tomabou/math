import GMP.Time.Search.Roots
import GMP.Graphic.Pivot

/-!
# The exact fundamental table from preorder intervals

The linear functional summing incidence rows in an interval evaluates
an edge by the two endpoint indicators. Its values on the completed
basis are the Kronecker entries because each selected edge separates
just itself and the active roots are precisely the component maxima.
-/

namespace GMP.Search.Intervals

open UMP UMP.Cover UMP.Augment UMP.Dictionary GMP.Graphic Module

def indicator (I : ℕ × ℕ) (x : ℕ) : Bit := if I.1 ≤ x ∧ x < I.2 then 1 else 0
def test (I : ℕ × ℕ) (x y : ℕ) := indicator I x - indicator I y

variable {n m : ℕ} {I : ℕ × ℕ} {x y : ℕ}

theorem inside (h : Tree.inside I x) : indicator I x = 1 := ite_eq_left h
theorem outside (h : ¬Tree.inside I x) : indicator I x = 0 := ite_eq_right h

theorem crosses (h : Tree.crosses I x y) : test I x y = 1 := by
  unfold Tree.crosses at h
  by_cases l : Tree.inside I x <;> by_cases r : Tree.inside I y
  · exact (h (iff_of_true l r)).elim
  · rw [test,inside l,outside r,sub_zero]
  · rw [test,outside l,inside r,zero_sub,CharTwo.neg_eq]
  · exact (h (iff_of_false l r)).elim

theorem no_cross (h : ¬Tree.crosses I x y) : test I x y = 0 := by
  have e := not_not.mp (show ¬¬(Tree.inside I x ↔ Tree.inside I y) from h)
  by_cases l : Tree.inside I x
  · rw [test,inside l,inside (e.mp l),sub_self]
  rw [test,outside l,outside (mt e.mpr l),sub_self]

variable {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {a : Array Tree.Row} (T : Tree.Chart G s a)

def interval : Index s (Blocks.active G.matrix s) → ℕ × ℕ
  | .inl (i,b) => T.cut (i.val,b)
  | .inr z => T.roots z.val

def sum (I : ℕ × ℕ) : (Fin n → Bit) →ₗ[Bit] Bit :=
  ∑ v : Fin n, indicator I (T.rank v).val • LinearMap.proj v

theorem sum_single (I : ℕ × ℕ) (v : Fin n) :
    sum T I (Pi.single v 1) = indicator I (T.rank v).val := by
  simp [sum,LinearMap.sum_apply,Pi.single_apply]

theorem sum_edge (I : ℕ × ℕ) (e : Fin m × Bool) :
    sum T I (G.incidence e) =
      test I (T.rank (G.edge e).1).val (T.rank (G.edge e).2).val := by
  have pt (v : Fin n) : Greedy.point v = Pi.single v 1 := by
    ext w
    simp [Greedy.point,Pi.single_apply,eq_comm]
  rw [Greedy.incidence_diff,Greedy.diff,map_sub,pt,pt,sum_single,sum_single]
  rfl

variable (hs : Independent G.matrix s)
  (h : Completed G.matrix s (Blocks.active G.matrix s))

include hs in
theorem coordinate (r : Index s (Blocks.active G.matrix s)) :
    h.basis.coord r = sum T (interval T r) := by
  apply h.basis.ext
  intro j
  rw [Basis.coord_apply,Basis.repr_self_apply,h.basis_apply]
  rcases r with ⟨⟨i,hi⟩,b⟩|⟨z,hz⟩ <;> rcases j with ⟨⟨k,hk⟩,d⟩|⟨w,hw⟩
  · have ei : (i,b) ∈ Instance.positions s := Instance.mem_positions.mpr hi
    have ek : (k,d) ∈ Instance.positions s := Instance.mem_positions.mpr hk
    rw [show augmentedColumns G.matrix s (Blocks.active G.matrix s) (.inl (⟨k,hk⟩,d)) =
      G.incidence (k,d) from rfl,sum_edge,interval]
    have e := T.edge_cross (i,b) ei (k,d) ek
    by_cases eq : (i,b) = (k,d)
    · rw [crosses (e.mpr eq)]
      simp [Prod.mk.injEq] at eq
      simp [eq.1,eq.2]
    rw [no_cross (mt e.mp eq)]
    simpa [Subtype.ext_iff,eq_comm] using eq
  · rw [show augmentedColumns G.matrix s (Blocks.active G.matrix s) (.inr ⟨w,hw⟩) =
      Pi.single w 1 from rfl,sum_single,interval,
      outside (T.excludes (i,b) (Instance.mem_positions.mpr hi) w ((Roots.chart_active T hs w).mp hw))]
    simp
  · rw [show augmentedColumns G.matrix s (Blocks.active G.matrix s) (.inl (⟨k,hk⟩,d)) =
      G.incidence (k,d) from rfl,sum_edge,interval]
    have root := T.root_mem z ((Roots.chart_active T hs z).mp hz)
    have same := T.components.closed (k,d) (Instance.mem_positions.mpr hk)
    rw [no_cross (by simp [Tree.crosses,root,same])]
    simp
  · rw [show augmentedColumns G.matrix s (Blocks.active G.matrix s) (.inr ⟨w,hw⟩) =
      Pi.single w 1 from rfl,sum_single,interval]
    have root := T.root_mem z ((Roots.chart_active T hs z).mp hz) w
    rw [(Roots.chart_active T hs w).mp hw] at root
    by_cases e : w = z
    · rw [inside (root.mpr e)]
      simp [e]
    rw [outside (mt root.mp e)]
    simp [e]

include hs in
theorem fundamental_eq (r : Index s (Blocks.active G.matrix s)) (e : Fin m × Bool) :
    fundamental h r e = test (interval T r) (T.rank (G.edge e).1).val (T.rank (G.edge e).2).val := by
  change h.basis.coord r (G.incidence e) = _
  rw [coordinate T hs h,sum_edge]

end GMP.Search.Intervals

