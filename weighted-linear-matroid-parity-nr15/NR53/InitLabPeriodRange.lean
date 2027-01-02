import NR53.InitLabPeriodShift
import NR53.LookDepth

/-! The actual installation and restoration code modifies at most the top level on each axis. An expired edge is removed only after its entire length has been paid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}

inductive Drift (t : ℕ) (h : Pile F) : Pile F → Prop where
  | resize (v : ℕ) (low : h.1 ≤ v+t) (high : v ≤ h.1+t) : Drift t h (Pile.resize h v)
  | push (j : ℕ) (v : F) (w : Data F) (i : ℕ) : Drift t h (Pile.add h t j v w i)
  | pop (p : 0 < h.2.1) (e : h.1 = t) : Drift t h (Pile.pop h)

theorem installed (v : TrueDepth h) (deny : Mem Bool) (y : Data F) (w : MapData F)
    (t i : ℕ) :
    let g := install deny y w t i h
    Drift t h (if g.1 then Pile.pop g.2 else g.2) := by
  dsimp only [install]
  split
  · split
    · exact .push _ _ _ _
    · apply Drift.resize
      · unfold longer;split <;> omega
      unfold longer;split <;> omega
  split
  · exact Drift.resize h.1 (by omega) (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  next a => exact Drift.pop (Nat.pos_of_ne_zero (mt v.head.mpr a.1.ne')) a.2
  exact .resize _ (by omega) (by omega)

theorem hop {U H : Type} [Fintype U] {B : Family F (Fin n) U} {R : Hubs B H}
    {P : H → FamilyOut F (Fin n)} (w : Look R x P) (i : Fin n)
    (v : TrueDepth (x.2 i.val)) :
    Drift (elapsed x) (x.2 i.val) ((hopBack x).2 i.val) := by
  change Drift _ _ (tab (blankPile F) (climb x).1.1.1.1.1.1 (popAt (climb x).2) i.val)
  have e := w.mid.data.length
  rw [tab_in _ _ (i.isLt.trans_eq e.symm),popAt,w.written]
  exact installed v _ _ _ _ _

/-! Use the height of the original cut measured from the bottom. Level zero at the bottom represents a path that never reached the cut. -/
def above (h : Pile F) (k : ℕ) := pathLength h (h.2.1-k)
def through (h : Pile F) (k : ℕ) := pathLength h (h.2.1-k+1)
def mark (D : ℕ) (h : Pile F) := h.2.1 - cutDepth D h

structure WithinTime (D t k : ℕ) (h : Pile F) : Prop where
  held : k ≤ h.2.1
  upper : above h k ≤ 4*D+t
  lower : k ≠ 0 → 4*D < through h k + t

theorem at_start (v : TrueDepth h) (D : ℕ) : WithinTime D 0 (mark D h) h := by
  obtain ⟨l,p,q⟩ := cut_spec v D
  have e : h.2.1-mark D h = cutDepth D h := by unfold mark;omega
  exact ⟨Nat.sub_le _ _,by rw [above,e,add_zero];exact p,
    fun w => by rw [through,e,add_zero];apply q;unfold mark at w;omega⟩

theorem WithinTime.no_pop (v : WithinTime D t k h) (p : 0 < D)
    (w : t+l < D+2) (e : k = h.2.1) (b : 0 < k) : l < h.1 := by
  have y := v.lower b.ne'
  rw [through,e,Nat.sub_self,zero_add,path_next,path_zero,zero_add] at y
  change 4*D < h.1+t at y
  omega

theorem WithinTime.height (v : WithinTime D t k h) (q : TrueDepth h) (w : t < D+2) :
    h.2.1-k ≤ above h k ∧ above h k ≤ 5*D+1 :=
  ⟨depth_bound q (Nat.sub_le _ _),by have := v.upper;omega⟩

/-! The upper path grows by at most elapsed time and the distance through the retained edge decreases by at most elapsed time. -/
theorem path_resized (h : Pile F) (u l t : ℕ)
    (a : h.1 ≤ u+t) (b : u ≤ h.1+t) :
    pathLength (Pile.resize h u) l ≤ pathLength h l + t ∧
    pathLength h l ≤ pathLength (Pile.resize h u) l + t := by
  cases l with
  | zero => simp
  | succ l =>
    rw [path_resize,path_pop]
    omega

theorem WithinTime.advance (v : WithinTime D t k h) (p : 0 < D)
    (w : t+l < D+2) (s : Drift l h g) : WithinTime D (t+l) k g := by
  obtain ⟨a,b,c⟩ := v
  unfold above at b
  unfold through at c
  cases s with
  | resize u r g =>
    have m := path_resized h u (h.2.1-k) l r g
    refine ⟨a,m.1.trans (by omega),fun y => ?_⟩
    have n := (path_resized h u (h.2.1-k+1) l r g).2
    have := c y
    change 4*D < pathLength (Pile.resize h u) (h.2.1-k+1) + (t+l)
    omega
  | push j u y i =>
    have e : (Pile.add h l j u y i).2.1-k = h.2.1-k+1 := by
      change h.2.1+1-k = _
      omega
    refine ⟨a.trans (Nat.le_succ _),?_,fun z => ?_⟩
    · rw [above,e,path_add _ _ _ _ _ _ (by omega)]
      omega
    rw [through,e,path_add _ _ _ _ _ _ (by omega)]
    have := c z
    omega
  | pop y z =>
    have a' : k < h.2.1 := by
      by_contra! e
      exact ((show WithinTime D t k h from ⟨a,b,c⟩).no_pop p w
        (le_antisymm a e) (y.trans_le e)).ne' z
    have r : h.2.1-k = (Pile.pop h).2.1-k+1 := by
      change _ = h.2.1-1-k+1
      omega
    refine ⟨show k ≤ h.2.1-1 by omega,?_,fun u => ?_⟩
    · rw [r,path_pop] at b
      unfold above
      omega
    have d := c u
    rw [r,path_pop] at d
    unfold through
    omega

theorem Drift.saved (s : Drift l h g) (e : k ≤ h.2.1) (i : ℕ) (b : i < k) :
    h.2.2 i = g.2.2 i := by
  cases s with
  | resize => rfl
  | pop => rfl
  | push => simp [Pile.add,store_other _ _ (show i ≠ h.2.1 by omega)]

/-! The pivot of a retained edge stays in its frame during a push and reappears as the new exposed pivot after a pop. -/
def savedName (h : Pile F) (pin k : ℕ) :=
  if k = h.2.1 then pin else (h.2.2 k).2.1

def restored (m : Bool × Pile F) := if m.1 then Pile.pop m.2 else m.2

def restoredPin (m : Bool × Pile F) (pin : ℕ) :=
  if m.1 then (Pile.top m.2).2.1 else pin

theorem mark_written (x : Data F) (w : MapData F) (h : Pile F) (t i : ℕ)
    (a : i < x.1.1) (b : k ≤ h.2.1) (v : TrueDepth h) :
    let m := install (blocked x w) x w t i h
    k ≤ (restored m).2.1 →
    savedName h (x.2.1 i) k = savedName (restored m) (restoredPin m (pinAt x w i)) k := by
  dsimp only [install]
  split
  next l =>
    split
    next q =>
      intro _
      have e : k ≠ h.2.1+1 := by omega
      simp only [savedName,restored,restoredPin,Bool.false_eq_true,ite_false,
        Pile.add,ite_eq_right e,store]
      split <;> rfl
    next q =>
      have z : x.2.1 i = pinAt x w i := by
        by_contra e
        exact q ((scatter_at _ _ _).mpr ⟨i,a,by simp [badMark,e]⟩)
      intro _
      rw [z]
      rfl
  next l =>
    rw [pinAt,ite_eq_right l]
    split
    · intro _;rfl
    dsimp only [restored,restoredPin]
    split
    · intro u
      change k ≤ h.2.1-1 at u
      have y : k ≠ h.2.1 := by
        by_contra e
        have d := v.head.mpr (show h.2.1 = 0 by omega)
        simp_all
      rw [savedName,ite_eq_right y,savedName]
      change _ = if k = h.2.1-1 then (h.2.2 (h.2.1-1)).2.1 else (h.2.2 k).2.1
      split
      next e => rw [e]
      rfl
    intro _
    rfl

end NR53.Branched.Rescan.Period
