import GMP.Time.Search.Triangular
import GMP.Tree.Chart

/-!
# The canonical active rows of a graphic dictionary

The singleton sweep of the reference solver leaves exactly the
largest numbered vertex in each component. Rooting the forest there
therefore gives the very same completed basis without doing any
numerical elimination.
-/

namespace GMP.Search.Roots

open UMP UMP.UnitPhase UMP.Augment UMP.Cover

variable {n m : ℕ} {F : Type} [Field F] [DecidableEq F]
  {A M : PairMatrix F n m} {s : UMP.Selection m} {Z : Finset (Fin n)}

theorem pivots (xs : List (Fin m)) {h : Completed A s Z} (tri : Triangular h) (ok : Valid h M) :
    let z := UnitPhase.pivots xs s Z M
    ∃ g : Completed A z.chosen z.active, Triangular g := by
  induction xs generalizing s Z M with
  | nil => exact ⟨h,tri⟩
  | cons i xs ih =>
    rw [UnitPhase.pivots]
    by_cases chosen : i ∈ s
    · rw [ite_eq_left chosen]
      exact ih tri ok
    rw [ite_eq_right chosen]
    cases out : findPivot M Z i with
    | none => exact ih tri ok
    | some pair =>
      rcases pair with ⟨x,y⟩
      have cert := findPivot_spec ok chosen
      rw [out] at cert
      obtain ⟨e,nz⟩ := cert
      simp only [store_eq]
      exact ih (tri.step ok e.next out) (update_valid ok nz e.next)

/-- The ordering is proved for the actual initial table used by HI. -/
theorem active (hs : Independent A s) (h : Completed A s (Blocks.active A s)) : Triangular h := by
  have eq : (Blocks.sweep A s).chosen = s := of_decide_eq_true (rankTest_iff.mpr hs)
  have run : ∃ g : Completed A (Blocks.sweep A s).chosen (Blocks.active A s), Triangular g := by
    unfold Blocks.active Blocks.sweep
    rw [Stored.sweep_eq,Stored.read_build]
    exact pivots _ (start A) (start_valid A)
  rw [eq] at run
  obtain ⟨_,t⟩ := run
  exact t

open GMP.Greedy

variable {G : Instance (Fin n) (Fin m)} {c : Greedy.Color n} {v : Fin n}

theorem location (hs : Independent G.matrix s)
    (comp : Components G (Instance.positions s) c) (maximal : ∀ x, x ≤ c x)
    (hv : v ∈ Blocks.active G.matrix s) : c v = v := by
  have h : Completed G.matrix s (Blocks.active G.matrix s) :=
    Blocks.complete G.matrix s (of_decide_eq_true (rankTest_iff.mpr hs))
  let z : ↥(Blocks.active G.matrix s) := ⟨v,hv⟩
  have zero : space G (Instance.positions s) ≤ LinearMap.ker (coord h z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,b⟩,hi,rfl⟩
    exact LinearMap.mem_ker.mpr (selected h z (Instance.mem_positions.mp hi) b)
  have path := LinearMap.mem_ker.mp (zero (comp.path v))
  rw [diff,map_sub,sub_eq_zero] at path
  have point_eq (x : Fin n) : point x = Pi.single x 1 := by
    ext i
    simp [point,Pi.single_apply,eq_comm]
  rcases (maximal v).eq_or_lt with e|lt
  · exact e.symm
  rw [point_eq,point_eq,singleton _ _ _ hv,ite_eq_left (show v = z.val from rfl),
    active hs h z _ lt] at path
  exact (one_ne_zero path).elim

theorem active_iff (hs : Independent G.matrix s)
    (comp : Components G (Instance.positions s) c) (maximal : ∀ x, x ≤ c x) (v : Fin n) :
    v ∈ Blocks.active G.matrix s ↔ c v = v := by
  refine ⟨location hs comp maximal,?_⟩
  intro fixed
  by_contra miss
  have h : Completed G.matrix s (Blocks.active G.matrix s) :=
    Blocks.complete G.matrix s (of_decide_eq_true (rankTest_iff.mpr hs))
  have all : cut c v = 0 := by
    apply h.basis.ext
    intro i
    rw [h.basis_apply,LinearMap.zero_apply]
    rcases i with ⟨⟨j,hj⟩,b⟩|⟨w,hw⟩
    · change cut c v (G.incidence (j,b)) = 0
      rw [incidence_diff,cut_diff,comp.closed _ (Instance.mem_positions.mpr hj),sub_self]
    · change cut c v (Pi.single w 1) = 0
      have e : point w = Pi.single w 1 := by ext i; simp [point,Pi.single_apply,eq_comm]
      rw [← e,cut_point,location hs comp maximal hw,ite_eq_right]
      exact fun eq => miss (eq ▸ hw)
  have hit := cut_point c v v
  rw [all,LinearMap.zero_apply,ite_eq_left fixed] at hit
  exact zero_ne_one hit

theorem chart_active {a : Array Tree.Row} (chart : Tree.Chart G s a)
    (hs : Independent G.matrix s) (v : Fin n) :
    v ∈ Blocks.active G.matrix s ↔ chart.c v = v :=
  active_iff hs chart.components chart.maximal v

end GMP.Search.Roots

