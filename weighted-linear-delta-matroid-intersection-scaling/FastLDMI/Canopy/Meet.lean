import FastLDMI.Canopy.Stages

/-! # The unique stage at which a pair of physical positions is read -/
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Unroll Arbor
variable {V K : Type} [DecidableEq V] {k : ℕ}
  {i j x y : V} {a : Fin k} {t : ℕ}
  {P : Input V K} {U : Finset V} {s : Fin k → Event V K}

def waits (m : Fin (k+1) → V → V) (i j : V) :=
  univ.filter fun n : Fin (k+1) => n = 0 ∨ m n i ≠ m n j

theorem active (m : Fin (k+1) → V → V) (i j : V) : (waits m i j).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩

def meet (m : Fin (k+1) → V → V) (i j : V) := (waits m i j).max' (active m i j)

variable [Fintype V] [Field K] (w : Unroll.Path P U s)
def groups (n : Fin (k+1)) := (w.x n.val).m
abbrev atTime := meet (groups w)

theorem symmetric (m : Fin (k+1) → V → V) (i j : V) : meet m i j = meet m j i := by
  have e : waits m i j = waits m j i := by simp [waits,ne_comm (a:=m _ i)]
  simp only [meet,e]

theorem before_iff (n : Fin (k+1)) (i j : V) :
    n ≤ atTime w i j ↔ n = 0 ∨ (w.x n.val).m i ≠ (w.x n.val).m j := by
  constructor
  · intro h
    by_cases u : n = 0
    · exact Or.inl u
    right
    have f := mem_filter.mp (max'_mem _ (active (groups w) i j)) |>.2
    change atTime w i j = 0 ∨ groups w (atTime w i j) i ≠ groups w (atTime w i j) j at f
    intro r
    rcases f with v|v
    · rw [v] at h; exact u (le_antisymm h (Fin.zero_le _))
    exact v (w.later r h (Nat.le_of_lt_succ (atTime w i j).isLt))
  intro r
  exact le_max' (waits (groups w) i j) n (mem_filter.mpr ⟨mem_univ _,r⟩)

theorem same_bridge (i j : V) {t : Fin (k+1)} (l : atTime w i j < t) :
    (w.x t.val).m i = (w.x t.val).m j := by
  by_contra b; exact l.not_ge ((before_iff w t i j).mpr (.inr b))

theorem atTime_first (h : (w.x 0).m i = (w.x 0).m j) : atTime w i j = 0 := by
  rcases (before_iff w _ i j).mp le_rfl with e|e
  · exact e
  exact (e (w.later h (Nat.zero_le _) (Nat.le_of_lt_succ (atTime w i j).isLt))).elim

theorem atTime_different {n : Fin (k+1)} (h : (w.x 0).m i ≠ (w.x 0).m j)
    (u : atTime w i j = n) : (w.x n.val).m i ≠ (w.x n.val).m j := by
  rcases (before_iff w n i j).mp u.ge with rfl|v
  · exact h
  exact v

theorem agree_meet {n : Fin (k+1)} (r : atTime w i j = n)
    (l : (w.x n.val).m i = (w.x n.val).m x) (u : (w.x n.val).m j = (w.x n.val).m y) :
    atTime w x y = n := by
  apply le_antisymm
  · by_contra! b
    let t := atTime w x y
    have a : t ≠ 0 := by intro f; change n < t at b; rw [f] at b; exact (Fin.not_lt_zero _ b)
    have f := ((before_iff w t x y).mp le_rfl).resolve_left a
    have g := same_bridge w i j (t:=t) (r ▸ b)
    have c : t.val ≤ k := Nat.le_of_lt_succ t.isLt
    exact f ((w.later l b.le c).symm.trans (g.trans (w.later u b.le c)))
  rw [before_iff,← l,← u]
  exact (before_iff w n i j).mp r.ge

theorem inside (r : atTime w i j = a.castSucc)
    (h : (w.x 0).m i ≠ (w.x 0).m j) :
    i ∈ (s a).scope ∧ j ∈ (s a).scope := by
  apply (w.step a).separate (atTime_different w h r)
  exact same_bridge w i j (t:=a.succ) (by rw [r]; exact Fin.castSucc_lt_succ)

end FastLDMI.Harvest
