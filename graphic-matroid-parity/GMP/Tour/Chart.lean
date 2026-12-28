import GMP.Tour.Arc
import GMP.Tree.Slots

/-!
# A spanning certificate from the canonical completion

Use one additional vertex n. Each component contributes one edge from
its largest vertex to n. For an original edge the fundamental cut is
the side of its DFS interval excluding its root. For an added edge it
is the whole original component. Connectivity follows from the actual
incidence span certificate of the forest.
-/

namespace GMP.Tour

open Finset

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {rows : Array Tree.Row} {c : Greedy.Color n} {home : ℕ → ℕ} {onTree : ℕ → Bool}

theorem on_component (w : Greedy.Components G (Instance.positions s) c)
    (P : ℕ → Prop) (same : ∀ e ∈ Instance.positions s,
      (P (G.edge e).1.val ↔ P (G.edge e).2.val)) (v : Fin n) :
    P v.val ↔ P (c v).val := by
  classical
  let f : Greedy.Vector n →ₗ[ZMod 2] ZMod 2 :=
    ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => P i.val), LinearMap.proj i
  have point (x : Fin n) : f (Greedy.point x) = if P x.val then 1 else 0 := by
    simp [f,LinearMap.sum_apply,Greedy.point]
  have kernel : Greedy.space G (Instance.positions s) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [Greedy.incidence_diff,Greedy.diff,map_sub,point,point,same _ he,sub_self]
  have along := LinearMap.mem_ker.mp (kernel (w.path v))
  rw [Greedy.diff,map_sub,point,point,sub_eq_zero] at along
  by_cases a : P v.val <;> by_cases b : P (c v).val <;> simp_all

def rootSlot (m : ℕ) (v : Fin n) := 2*m+v.val

theorem edge_cases {j : ℕ} (hj : j < 2*m+n) :
    (∃ e : Tree.Edge m, j = Tree.slot e) ∨ (∃ v : Fin n, j = rootSlot m v) := by
  by_cases lt : j < 2*m
  · obtain ⟨e,eq⟩ := Tree.at_slot lt
    exact .inl ⟨e,eq.symm⟩
  exact .inr ⟨⟨j-2*m,by omega⟩,by simp [rootSlot]; omega⟩

structure Embedded (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m)) (c : Greedy.Color n)
    (home : ℕ → ℕ) (onTree : ℕ → Bool) : Prop where
  vertex : ∀ x < n+1, home x = x
  left : ∀ e, home (arc (n+1) (Tree.slot e) false) = (G.edge e).1.val
  right : ∀ e, home (arc (n+1) (Tree.slot e) true) = (G.edge e).2.val
  ordinary : ∀ e, onTree (Tree.slot e) = true ↔ e ∈ Instance.positions s
  root : ∀ v : Fin n, home (arc (n+1) (rootSlot m v) false) = v.val
  tip : ∀ v : Fin n, home (arc (n+1) (rootSlot m v) true) = n
  active : ∀ v : Fin n, onTree (rootSlot m v) = true ↔ c v = v

namespace Embedded

variable {chart : Tree.Chart G s rows}

theorem connected (a : Embedded G s chart.c home onTree) (P : ℕ → Prop)
    (along : ∀ j < 2*m+n, onTree j = true →
      (P (home (arc (n+1) j false)) ↔ P (home (arc (n+1) j true)))) :
    ∀ u < n+1, ∀ v < n+1, P u → P v := by
  have forest (e : Tree.Edge m) (he : e ∈ Instance.positions s) :
      P (G.edge e).1.val ↔ P (G.edge e).2.val := by
    have same := along _ ((Tree.slot_lt e).trans_le (Nat.le_add_right _ n)) ((a.ordinary e).mpr he)
    rwa [a.left,a.right] at same
  have toTop (v : ℕ) (hv : v < n+1) : P v ↔ P n := by
    rcases (Nat.lt_succ_iff.mp hv).eq_or_lt with rfl|lt
    · rfl
    let x : Fin n := ⟨v,lt⟩
    have bound : rootSlot m (chart.c x) < 2*m+n := by unfold rootSlot; omega
    have endEdge := along _ bound ((a.active _).mpr (chart.fixed x))
    rw [a.root,a.tip] at endEdge
    exact (on_component chart.components P forest x).trans endEdge
  exact fun u hu v hv => ((toTop u hu).trans (toTop v hv).symm).mp

def sideOf (chart : Tree.Chart G s rows) (I : ℕ × ℕ) (x : ℕ) :=
  if h : x < n then Tree.inside I (chart.rank ⟨x,h⟩).val else False

theorem sideOf_at (chart : Tree.Chart G s rows) (I : ℕ × ℕ) (v : Fin n) :
    sideOf chart I v.val ↔ Tree.inside I (chart.rank v).val := by simp [sideOf]

theorem sideOf_top (chart : Tree.Chart G s rows) (I : ℕ × ℕ) :
    ¬ sideOf chart I n := by simp [sideOf]

theorem ordinary_cut (a : Embedded G s chart.c home onTree) (e : Tree.Edge m)
    (he : e ∈ Instance.positions s) :
    Cut (n+1) (2*m+n) home onTree (Tree.slot e) (sideOf chart (chart.cut e)) := by
  intro j hj live
  rcases edge_cases hj with ⟨f,rfl⟩|⟨v,rfl⟩
  · have hf := (a.ordinary f).mp live
    rw [a.left,a.right,sideOf_at,sideOf_at,Tree.slot_injective.eq_iff]
    exact (chart.edge_cross e he f hf).trans eq_comm
  have hv := (a.active v).mp live
  have ne : rootSlot m v ≠ Tree.slot e := by unfold rootSlot; have := Tree.slot_lt e; omega
  rw [a.root,a.tip,sideOf_at]
  simp [sideOf_top,chart.excludes _ he _ hv,ne]

theorem root_cut (a : Embedded G s chart.c home onTree) (v : Fin n) (hv : chart.c v = v) :
    Cut (n+1) (2*m+n) home onTree (rootSlot m v) (sideOf chart (chart.roots v)) := by
  intro j hj live
  rcases edge_cases hj with ⟨f,rfl⟩|⟨x,rfl⟩
  · have hf := (a.ordinary f).mp live
    have ne : Tree.slot f ≠ rootSlot m v := by unfold rootSlot; have := Tree.slot_lt f; omega
    rw [a.left,a.right,sideOf_at,sideOf_at,chart.root_mem _ hv,chart.root_mem _ hv,
      chart.components.closed _ hf]
    simp [ne]
  have hx := (a.active x).mp live
  rw [a.root,a.tip,sideOf_at,chart.root_mem _ hv,hx]
  simp [sideOf_top,rootSlot,Fin.ext_iff]

theorem spanning (a : Embedded G s chart.c home onTree) :
    Spanning (n+1) (2*m+n) home onTree := by
  refine ⟨Nat.zero_lt_succ _,a.vertex,?_,?_,a.connected⟩
  · intro j hj b
    rcases edge_cases hj with ⟨f,rfl⟩|⟨v,rfl⟩
    · cases b <;> simp [a.left,a.right]
    cases b <;> simp [a.root,a.tip]
  intro j hj live
  rcases edge_cases hj with ⟨e,rfl⟩|⟨v,rfl⟩
  · exact ⟨_,a.ordinary_cut e ((a.ordinary _).mp live)⟩
  exact ⟨_,a.root_cut v ((a.active _).mp live)⟩

end Embedded
end GMP.Tour
