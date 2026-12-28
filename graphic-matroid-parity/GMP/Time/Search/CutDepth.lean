import GMP.Time.Search.CutLeaves
import GMP.Time.Search.Side

/-!
# The numeric forest is acyclic

The rank is one on maximal cuts and decreases with the creation
index elsewhere. The outgoing pointer at a padded address is zero.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI

variable {n m k i j a : ℕ} {x : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Family (Node n m)} {u : Token (Node n m)}
  {q : Book} {p : Tags.Table} {b : Memo} {d : Table}

def rank (N i : ℕ) := if i=0 then 0 else if i < N then 1 else 2*N+2-i

theorem rank_pos (h : 0 < i) (hi : i < 2*n) : 0 < rank n i := by
  unfold rank; split_ifs <;> omega

theorem rank_bound (n i : ℕ) : rank n i ≤ 2*n+2 := by unfold rank; split_ifs <;> omega

theorem Frame.rank_parent (h : Frame f c t k p q) (keep : f.keep k i) :
    let N := Tree.capacity n m
    rank N (f.cursor k (.wall i)).1 < rank N (f.cid k i) := by
  intro N
  by_cases a : (f.chain k (.wall i)).Nonempty
  · have newer := h.date.after keep.1 (Finset.min'_mem _ a)
    let j := (f.chain k (.wall i)).min' a
    have ne : ¬ f.outer k i := a.ne_empty
    have nz : 0 < f.cid k j := Family.cid_pos _ _ _
    have hi : i < N := keep.1.trans h.book.bound
    rw [Family.cursor_nonempty a]
    change rank N (f.cid k j) < rank N (if f.outer k i then num (f.row i).bud else N+i)
    rw [ite_eq_right ne]
    have ineq : i < j := newer
    by_cases b : f.outer k j
    · have eq : f.cid k j = num (f.row j).bud := ite_eq_left b
      have lt : f.cid k j < N := eq ▸ bound (f.row j).bud
      unfold rank; split_ifs <;> omega
    have eq : f.cid k j = N+j := ite_eq_right b
    rw [eq]
    unfold rank; split_ifs <;> omega
  rw [Family.cursor_blank (Finset.not_nonempty_iff_eq_empty.mp a)]
  exact rank_pos (Family.cid_pos _ _ _) (Family.cid_bound h.book.bound keep.1)

theorem Recorded.parent (w : Recorded d f c t k) (h : Frame f c t k p q)
    (i : ℕ) (hi : i < 2*Tree.capacity n m) :
    let N := Tree.capacity n m
    let r := (getRow d i).parent
    r < 2*N ∧ (i = 0 → r = 0) ∧ (0 < i → rank N r < rank N i) := by
  by_cases live : ∃ j, f.keep k j ∧ i = f.cid k j
  · obtain ⟨j,keep,rfl⟩ := live
    have eq : (getRow d (f.cid k j)).parent = (f.cursor k (.wall j)).1 := by
      unfold Row.parent
      rw [w.active _ keep]
      rfl
    rw [eq]
    exact ⟨Family.cursor_bound h.book.bound _ _,fun e => ((Family.cid_pos _ _ _).ne' e).elim,
      fun _ => h.rank_parent keep⟩
  have no (j) (a : f.keep k j) (eq : i = f.cid k j) := live ⟨j,a,eq⟩
  have zero : (getRow d i).parent = 0 := by unfold Row.parent; rw [w.other i hi no]; rfl
  rw [zero]
  exact ⟨Nat.mul_pos (by decide) (N_pos _ _),fun _ => rfl,fun l => rank_pos l hi⟩

def Recorded.fits (w : Recorded d f c t k) (h : Frame f c t k p q) :
    Fits (Tree.capacity n m,d) where
  pos := N_pos _ _
  size := w.size
  fixed := (w.parent h _ (Nat.mul_pos (by decide) (N_pos _ _))).2.1 rfl
  cutParent := fun x hx => (w.parent h x hx).1
  rawParent := by
    intro x hx
    change x < Tree.capacity n m at hx
    change (getRow d x).smallest < 2*Tree.capacity n m
    by_cases e : x=0
    · subst x; rw [w.zero]; omega
    rw [← num_decode (Nat.pos_of_ne_zero e) hx,w.raw]
    exact Family.cursor_bound h.book.bound _ _
  depth := rank (Tree.capacity n m)
  bound := 2*Tree.capacity n m+2
  finite := fun x _ => rank_bound _ _
  older := fun x a b => (w.parent h x b).2.2 a

end GMP.Search.Frozen
