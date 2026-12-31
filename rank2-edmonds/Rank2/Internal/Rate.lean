import Rank2.Internal.Clue

/-! Each tree edge, after a proposed step, supplies a ratio for
reconstructing the predicted row. A single test flag per edge also
records regularity and liveness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Surface Transfer Pencil Frag
open Forest (Tree)

abbrev RateIn := Both Flag (Both Scalar (Face 3))
abbrev Rate := Both Flag Scalar
abbrev Rates (m : ℕ) := Table (Fin m) Rate

namespace Rate
variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {u : A K} {M : Surface m K}
    {T : Tree (Support.all m)} {r i : Fin m} {x : K}

def alive (e : Sheet A m) (i : Fin m) : Code A Flag :=
  opposite (every fun p => .isZero (e (vector i p) none))

def edge (e : Sheet A 3) : Code A Flag :=
  both (opposite (.isZero (Sheet.wedgeF e 1 2)))
    (opposite (.isZero (Sheet.wedgeF e 2 1)))

def ratio (e : Sheet A 3) : Code A Scalar :=
  .divide (.sub (.lit false) (Sheet.wedgeF e 1 2)) (Sheet.wedgeF e 2 1)

def nonsingular (e : Sheet A 3) (x : Code A Scalar) : Code A Flag :=
  opposite (.isZero (determinant (minus identity (times (Sheet.pivot e 0) (probe x)))))

def compute : Code RateIn Rate :=
  let s := Sheet.view (Code.snd.seq .snd : Code RateIn (Face 3))
  let p := (Code.snd.seq .fst : Code RateIn Scalar)
  let n := Sheet.raised s 0 p
  .pair (both (nonsingular s p) (both (alive n 2) (either .fst (edge n))))
    (.cond .fst (.lit true) (ratio n))

theorem alive_iff (e : Sheet A m) (i : Fin m) (u : A K) :
    val (alive e i) u = true ↔ col (Surface.rhs (ev e u)) i ≠ 0 := by
  rw [alive,val_opposite,val_every]
  apply not_congr
  simp only [val_isZero,decide_eq_true_eq]
  exact ⟨fun h => by ext p j; cases j; exact h p,fun h p => congrFun (congrFun h p) ()⟩

theorem edge_iff (e : Sheet A 3) (u : A K) :
    val (edge e) u = true ↔
      Surface.interaction (ev e u) 1 2 ≠ 0 ∧ Surface.interaction (ev e u) 2 1 ≠ 0 := by
  rw [edge,val_both,val_opposite,val_opposite,val_isZero,val_isZero,
    decide_eq_true_eq,decide_eq_true_eq,Sheet.ev_wedgeF,Sheet.ev_wedgeF]

theorem ratio_eq (e : Sheet A 3) (u : A K) :
    val (ratio e) u = -Surface.interaction (ev e u) 1 2 / Surface.interaction (ev e u) 2 1 := by
  rw [ratio,val_divide,val_sub,val_false,zero_sub,Sheet.ev_wedgeF,Sheet.ev_wedgeF]

theorem nonsingular_iff (e : Sheet A 3) (p : Code A Scalar) (u : A K) :
    val (nonsingular e p) u = true ↔ Surface.det (ev e u) 0 (val p u) ≠ 0 := by
  rw [nonsingular,val_opposite,val_isZero,decide_eq_true_eq,val_determinant,ev_minus,
    ev_identity,ev_times,ev_probe]
  rfl

def pack (p : Fin m → Fin m) (M : Surface m K) (r : Fin m) (x : K) (i : Fin m) : RateIn K :=
  (decide (p i = i),x,M.chart r (p i) i)

def gather (p : Fin m → Fin m) (M : Surface m K) (r : Fin m) (x : K) : Rates m K :=
  fun i => val compute (pack p M r x i)

omit [DecidableEq K] in
theorem self_iff (T : Tree (Support.all m)) (i : Fin m) : T.parent i = i ↔ i = T.root := by
  constructor
  · intro h
    by_contra he
    have hu := T.up i rfl he
    rw [h] at hu
    omega
  · rintro rfl; exact T.rooted

theorem flag_iff (T : Tree (Support.all m)) (M : Surface m K) (r i : Fin m) (x : K) :
    let N := M.update r x
    (gather T.parent M r x i).1 = true ↔
      regular M.mid (scales (spike r x)) ∧ col N.rhs i ≠ 0 ∧
      (i ≠ T.root → Forest.orient N.mid N.rhs (T.parent i) i ≠ 0 ∧
        Forest.orient N.mid N.rhs i (T.parent i) ≠ 0) := by
  simp only [gather,compute,val_pair]
  rw [val_both,val_both,nonsingular_iff,alive_iff,val_either,edge_iff,
    Sheet.ev_raised]
  change (M.chart r (T.parent i) i).det 0 x ≠ 0 ∧
      col ((M.chart r (T.parent i) i).update 0 x).rhs 2 ≠ 0 ∧
      (decide (T.parent i = i) = true ∨
        ((M.chart r (T.parent i) i).update 0 x).interaction 1 2 ≠ 0 ∧
        ((M.chart r (T.parent i) i).update 0 x).interaction 2 1 ≠ 0) ↔ _
  rw [chart_det,det_iff,chart_update,chart_forward,chart_backward,decide_eq_true_eq,self_iff]
  simp only [orient_eq,interaction]
  rw [← or_iff_not_imp_left]
  rfl

theorem value_eq (T : Tree (Support.all m)) (M : Surface m K) (r i : Fin m) (x : K) :
    (gather T.parent M r x i).2 =
      if i = T.root then 1 else T.ratio (M.update r x).mid (M.update r x).rhs i := by
  simp only [gather,compute,val_pair]
  rw [val_cond,val_true,ratio_eq,Sheet.ev_raised]
  change (if decide (T.parent i = i) then (1 : K) else
    -((M.chart r (T.parent i) i).update 0 x).interaction 1 2 /
    ((M.chart r (T.parent i) i).update 0 x).interaction 2 1) = _
  rw [chart_update,chart_forward,chart_backward]
  simp only [decide_eq_true_eq,self_iff,Tree.ratio,orient_eq,interaction]

theorem safe_iff (T : Tree (Support.all m)) (M : Surface m K) (r : Fin m) (x : K) :
    (∀ i, (gather T.parent M r x i).1 = true) ↔
      regular M.mid (scales (spike r x)) ∧ Safe T (M.update r x).mid (M.update r x).rhs := by
  constructor
  · intro h
    have hh i := (flag_iff T M r i x).mp (h i)
    exact ⟨(hh T.root).1,fun i _ => (hh i).2.1,fun i _ => (hh i).2.2⟩
  · intro h i
    exact (flag_iff T M r i x).mpr ⟨h.1,h.2.live i rfl,h.2.edges i rfl⟩

end Rate
end Rank2.Internal.Bridge
