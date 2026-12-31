import NR53.RiseRank

/-! Forget the partition of the axes outside growing parts. A release
can then be unary, even if it changes the pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Stages.Stage
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable {a b c : Stage I} {p q : I → ℤ} {i j : I}

def hotOnly (a : Stage I) : Stage I where
  pin i := if a.level i = 2 then a.pin i else i
  level i := if a.level i = 2 then 2 else 0
  fixed i := by split <;> simp_all only [a.common,a.fixed,↓reduceIte]
  common i := by split <;> simp_all only [a.common,↓reduceIte]
  max i := by split <;> omega

@[simp] theorem hot_level : a.hotOnly.level i = 2 ↔ a.level i = 2 := by
  simp [hotOnly]

theorem stays_grow (s : Stays a b) (t : b.Joins c) (e : a.level i = 2) :
    c.level i = 2 := by
  by_contra h
  have := c.max i
  have := (t.locked i (by omega)).2
  have := (s i e).2
  omega

theorem hot_joins (s : Stays a b) (t : b.Joins c) : a.hotOnly.Joins c.hotOnly := by
  constructor
  · intro i
    by_cases e : a.level i = 2
    · have y := stays_grow s t e
      have v := stays_grow s t ((a.common i).trans e)
      rw [← (s i e).1] at v
      simp only [hotOnly,e,y,v,↓reduceIte,← (s i e).1,t.coarser]
    · simp only [hotOnly,e,↓reduceIte]
  · intro i h
    have v : c.level i ≠ 2 := mt hot_level.mpr h.ne
    have w := mt (stays_grow s t (i := i)) v
    simp only [hotOnly,v,w,↓reduceIte,le_refl,and_self]
  · intro k e u y
    have f := hot_level.mp u
    have g := stays_grow s t f
    have l : c.pin k = k := by simpa only [hotOnly,g,↓reduceIte] using e
    have h : b.pin k = k := by
      apply t.reuse _ l (s k f).2
      intro i m
      have v := (c.on_part m).symm.trans g
      have w := y i (c.hotOnly.member.mpr (by
        simp only [hotOnly,v,↓reduceIte,c.member.mp m]))
      by_cases r : a.level i = 2
      · simpa only [hotOnly,r,f,↓reduceIte,← (s i r).1,← (s k f).1] using w
      · simp only [hotOnly,f,r,↓reduceIte] at w
        exact (r (w.symm ▸ (a.common k).trans f)).elim
    exact (ite_eq_left f).trans ((s k f).1.symm.trans h)

end NR53.Stages.Stage
