import NR53.LevelCells
import NR53.TrueDepth
import NR53.Loops

/-! Lengths along one root path. An indexed read recovers the current edge or a saved length at any specified level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}

def lengthAt (h : Pile F) (d : ℕ) :=
  if d = 0 then h.1 else (h.2.2 (h.2.1-d)).1

def pathLength (h : Pile F) (d : ℕ) :=
  ∑ j ∈ range d, lengthAt h j

theorem length_past (x : Cabinet F) (i : Fin n) (d : ℕ) :
    lengthAt (x.2 i.val) d = (past x d i).1 := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [lengthAt,ite_eq_right (Nat.succ_ne_zero _),past_lower,lower,Pile.pop,Pile.top,
      past_depth,past_data,Nat.sub_sub]
    rfl

theorem length_pos (v : TrueDepth h) (l : d < h.2.1) : 0 < lengthAt h d := by
  rw [lengthAt]
  split
  next e => exact Nat.pos_of_ne_zero (mt v.head.mp (by omega))
  next e => exact Nat.pos_of_ne_zero (mt (v.below _ (by omega)).mp (by omega))

@[simp] theorem path_zero (h : Pile F) : pathLength h 0 = 0 := sum_range_zero _

theorem path_next (h : Pile F) (d : ℕ) :
    pathLength h (d+1) = pathLength h d + lengthAt h d := sum_range_succ _ _

theorem path_mono (h : Pile F) (l : d ≤ e) : pathLength h d ≤ pathLength h e :=
  sum_le_sum_of_subset (range_mono l)

theorem depth_bound (v : TrueDepth h) (l : d ≤ h.2.1) : d ≤ pathLength h d := by
  calc
    d = ∑ _ ∈ range d, 1 := by simp
    _ ≤ _ := sum_le_sum fun _ m => length_pos v ((mem_range.mp m).trans_le l)

/-! Find the first branch whose inner end exceeds the distance limit. Positive integer lengths bound the scan even when the full pile is very deep. -/
def descend (D : ℕ) (h : Pile F) (q : ℕ × ℕ) :=
  if q.1 < h.2.1 ∧ q.2 + lengthAt h q.1 ≤ 4*D then
    (q.1+1,q.2+lengthAt h q.1) else q

def measure (D : ℕ) (h : Pile F) :=
  scan (0,0) (fun _ => descend D h)

def cutDepth (D : ℕ) (h : Pile F) := (measure D h (4*D+1)).1

theorem measure_ok (D : ℕ) (h : Pile F) (t : ℕ) :
    let q := measure D h t
    q.1 ≤ h.2.1 ∧ q.2 = pathLength h q.1 ∧ q.2 ≤ 4*D ∧
      (q.1 = t ∨ q.1 = h.2.1 ∨ 4*D < pathLength h (q.1+1)) := by
  induction t with
  | zero => exact ⟨Nat.zero_le _,(path_zero _).symm,Nat.zero_le _,.inl rfl⟩
  | succ t ih =>
    obtain ⟨l,p,b,y⟩ := ih
    rw [show measure D h (t+1) = descend D h (measure D h t) from rfl]
    dsimp only [descend]
    split
    next z =>
      have q := z.1
      have u := z.2
      rw [p,← path_next] at u
      exact ⟨q,by rw [path_next,p],z.2,Or.inl (congrArg Nat.succ (by omega))⟩
    next z =>
      refine ⟨l,p,b,.inr ?_⟩
      rw [p,← path_next] at z
      omega

/-! The cut depth counts exactly the retained upper branches. Equality at the boundary keeps the edge above the cut. -/
theorem cut_spec (v : TrueDepth h) (D : ℕ) :
    cutDepth D h ≤ h.2.1 ∧ pathLength h (cutDepth D h) ≤ 4*D ∧
    (cutDepth D h < h.2.1 → 4*D < pathLength h (cutDepth D h+1)) := by
  obtain ⟨l,p,b,y⟩ := measure_ok D h (4*D+1)
  rw [p] at b
  have e := depth_bound v l
  unfold cutDepth
  exact ⟨l,b,fun q => by omega⟩

theorem cut_upper (v : TrueDepth h) (D : ℕ) :
    cutDepth D h ≤ 4*D :=
  (depth_bound v (cut_spec v D).1).trans (cut_spec v D).2.1

theorem crossing_iff (v : TrueDepth h) (l : d < h.2.1) :
    cutDepth D h = d ↔ pathLength h d ≤ 4*D ∧ 4*D < pathLength h (d+1) := by
  obtain ⟨_,w,u⟩ := cut_spec v D
  constructor
  · rintro rfl
    exact ⟨w,u l⟩
  rintro ⟨p,q⟩
  rcases lt_trichotomy (cutDepth D h) d with a|a|a
  · exact False.elim ((u (a.trans l)).not_ge ((path_mono h a).trans p))
  · exact a
  exact False.elim (q.not_ge ((path_mono h a).trans w))

end NR53.Branched.Rescan.Period
