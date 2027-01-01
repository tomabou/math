import FastLDMI.HI.Activation

/-!
# Restarting at the current row
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {e a i x y c f g u v b r : V T I R} {H P Q X Y : Finset (V T I R)}
    {p : V T I R → V T I R}

theorem Raised.far (q : Raised B C d H X b r c g f p)
    (m : x ∈ B.assigned) (n : y ∉ insert b (insert r H)) : C.matrix x y = B.matrix x y := by
  obtain ⟨xb,xr⟩ := q.patch.original (q.layout.old.marked m)
  simp only [mem_insert,not_or] at n
  rw [q.patch.table]
  exact q.patch.ins.fixed xb xr n.1 n.2.1
    (q.patch.nohit (disjoint_left.mp q.layout.oldX m)) (fun k => (n.2.2 k).elim)

namespace Event
variable (s : Event B d C H e a)
include s

theorem far (m : i ∈ B.assigned) (n : y ∉ C.known) : C.matrix i y = B.matrix i y := by
  have no : y ∉ H := fun t => n (s.claim.within t)
  cases s with
  | discover h f => exact (h.double_raised f).far m no
  | merge => rfl
  | tie h t k p sm => exact (h.tie_raised t k p sm).far m no

theorem distinct (hi : i ∈ B.assigned) (hy : y ∈ B.assigned) (ne : C.owner i ≠ C.owner y) :
    B.owner i ≠ B.owner y := by
  intro eq
  have lab := s.advance.old.marked
  have keep := s.claim.union (lab hi) (B.mem_block.mpr ⟨lab hy,eq.symm⟩)
  exact ne (C.mem_block.mp keep).2.symm

variable (new : Activated B C d u) (w : Window B d (B.rank u))
include new w

theorem restart : Window C d (C.rank u) := by
  have old := s.advance.old
  have upd := s.advance
  have row := old.live new.row
  have now := s.forest
  constructor
  · intro i hi j hj ne hit
    have a := now.inactive _ hi _ hit ne
    have b := now.inactive _ hj _ (now.alt.flip hit) ne.symm
    by_cases l : i ∈ B.active
    · by_cases r : j ∈ B.active
      · have li := old.live l
        have rj := old.live r
        rw [Edge,← upd.unchanged _ li _ rj] at hit
        obtain ⟨k,first⟩ := w.cross _ li _ rj (s.distinct li rj ne) hit
        rw [upd.level _ li,upd.level _ rj]
        refine ⟨k,fun eq => ?_⟩
        exact le_max_iff.mpr ((le_max_iff.mp (first eq)).imp
          (upd.ranked _ row _ li).mpr (upd.ranked _ row _ rj).mpr)
      exact ⟨by rw [Nat.add_comm]; exact new.sum _ b r _ hi (now.alt.flip hit),
        fun _ => (new.later _ b r).le.trans (le_max_right ..)⟩
    exact ⟨new.sum _ a l _ hj hit,fun _ => (new.later _ a l).le.trans (le_max_left ..)⟩
  intro i hi j n hit
  by_cases was : i ∈ B.assigned
  · have off : j ∉ B.known := fun k => n (by rw [s.claim.cover]; exact mem_union_left _ k)
    rw [Edge,s.far was n] at hit
    obtain ⟨a,b⟩ := w.unseen _ was _ off hit
    rw [upd.level _ was]
    exact ⟨a,fun eq => (upd.ranked _ row _ was).mpr (b eq)⟩
  have act : i ∈ C.active := by
    by_contra bad
    exact n (C.mem_block.mp (now.quiet _ hi bad _ hit)).1
  have k := new.high _ act (fun a => was (old.live a))
  omega

end Event
end FastLDMI.HI
