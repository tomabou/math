import NR53.Listed
import NR53.FixedLogic

/-! A live position has two scalar coordinates. Numbering within a
bucket is permanent even when a pivot shifts absolute timestamps. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

abbrev Seat := ℕ × ℕ

def seat (c : Config V) (s : UMP.HI.State V F) (x : V) : Seat :=
  let h := c.height s x
  (h,(s.vl.bucket h).idxOf x)

def earlier (i j : Seat) := decide (i.1 < j.1) || (decide (i.1 = j.1) && decide (i.2 < j.2))

theorem idx_pos (ok : c.ChartSource s) (slots : SlotOrder s)
    (m : x ∈ s.vl.bucket k) (n : y ∈ s.vl.bucket k) :
    (s.vl.bucket k).idxOf x < (s.vl.bucket k).idxOf y ↔ s.pos x < s.pos y := by
  have f : ∀ i j, i ∈ s.vl.bucket k → j ∈ s.vl.bucket k →
      (s.vl.bucket k).idxOf i < (s.vl.bucket k).idxOf j → s.pos i ≤ s.pos j := by
    intro i j hi hj l
    have a := List.pairwise_iff_getElem.mp (slots k) _ _
      (List.idxOf_lt_length_of_mem hi) (List.idxOf_lt_length_of_mem hj) l
    simpa only [List.getElem_idxOf] using a
  constructor
  · intro h
    refine lt_of_le_of_ne (f _ _ m n h) fun e => ?_
    exact h.ne ((List.idxOf_inj m).mpr (ok.1.1.places.pos _ _
      (ok.1.1.places.slots _ _ m).1 (ok.1.1.places.slots _ _ n).1 e))
  · intro h
    by_contra! g
    rcases g.eq_or_lt with a|b
    · exact h.ne (congrArg s.pos ((List.idxOf_inj m).mp a.symm))
    · exact h.not_ge (f _ _ n m b)

theorem earlier_iff (ok : c.ChartSource s) (slots : SlotOrder s) (bound : Bounded s)
    (m : s.Listed x) (n : s.Listed y) :
    earlier (seat c s x) (seat c s y) = decide (c.rank s x < c.rank s y) := by
  obtain ⟨lx,hx⟩ := listed_label ok m
  obtain ⟨ly,hy⟩ := listed_label ok n
  apply Bool.eq_iff_iff.mpr
  simp only [earlier,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [seat]
  rw [← not_le (a := c.rank s y),rank_le (bound _ ly).le (bound _ lx).le]
  by_cases e : c.height s x = c.height s y
  · rw [e] at hx ⊢
    simp [idx_pos ok slots hx hy]
  · omega

omit [Fintype V] [DecidableEq V] in
theorem fixed_earlier {X : Type} {i j : X → Seat} (a : Fixed F i) (b : Fixed F j) :
    Fixed F (fun t => earlier (i t) (j t)) :=
  (a.fst.lt b.fst).either ((a.fst.eq b.fst).both (a.snd.lt b.snd))

end NR53.Ordinary.HI
