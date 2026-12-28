import GMP.Cluster.Rake.Book

/-!
# Appending an internal node and retiring its two child roots
-/

namespace GMP.Cluster.Rake

variable {N c b r x y z j k : ℕ} {f : Shape} {a : Slots} {p : Journal} {mode : Bool}

theorem Catalog.grow (h : Catalog N c f p) (left : Valid c j) (right : Valid c k)
    (ne : j ≠ k) (lj : Fresh c p j) (rk : Fresh c p k)
    (ok : Band.Exact N f ((p j).band.join (p k).band mode)) :
    Catalog N (c+1) f (addPage c p (mergePage p j k mode)) := by
  have cap := h.fits
  let u := mergePage p j k mode
  have fork : Fork (c+1) (addPage c p u) := by
    have oldL := addPage_old p u left.2
    have oldR := addPage_old p u right.2
    have l : (addPage c p u (c+1)).left = j := by rw [addPage_last]; rfl
    have r : (addPage c p u (c+1)).right = k := by rw [addPage_last]; rfl
    refine ⟨by rw [l]; exact ⟨left.1,Nat.lt_succ_of_le left.2⟩,
      by rw [r]; exact ⟨right.1,Nat.lt_succ_of_le right.2⟩,
      by rw [l,r]; exact ne,?_,?_,?_,?_⟩
    · rw [l,r,oldL,oldR,addPage_last]; rfl
    · rw [l,r,oldL,oldR,addPage_last]; rfl
    · rw [l,oldL,addPage_last]
      exact Nat.lt_succ_of_le (le_max_left _ _)
    rw [r,oldR,addPage_last]
    exact Nat.lt_succ_of_le (le_max_right _ _)
  have fresh {i z : ℕ} (hi : Valid c i) (mem : (p i).owns z) (other : u.owns z) : False := by
    rcases other with same|same
    · have eq : j = z := same
      exact lj i hi (eq.symm ▸ mem)
    have eq : k = z := same
    exact rk i hi (eq.symm ▸ mem)
  refine ⟨cap.trans (Nat.le_succ _),?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [addPage_old _ _ (hi.2.trans cap)]
    exact h.leaf i hi
  · intro i low high
    rcases high.eq_or_lt with rfl|lt
    · exact fork
    exact (h.fork i low (Nat.le_of_lt_succ lt)).preserve (Nat.le_of_lt_succ lt) _
  · intro i hi
    rcases hi.2.eq_or_lt with rfl|lt
    · rw [addPage_last]
      exact Nat.add_pos_left (h.positive _ left) _
    rw [addPage_old _ _ (Nat.le_of_lt_succ lt)]
    exact h.positive _ ⟨hi.1,Nat.le_of_lt_succ lt⟩
  · intro i hi
    rcases hi.2.eq_or_lt with rfl|lt
    · rw [addPage_last]
      exact ok
    rw [addPage_old _ _ (Nat.le_of_lt_succ lt)]
    exact h.boundary _ ⟨hi.1,Nat.le_of_lt_succ lt⟩
  intro i hi m hm v pos a' b'
  rcases hi.2.eq_or_lt with rfl|li
  · rw [addPage_last] at a'
    rcases hm.2.eq_or_lt with rfl|lm
    · rfl
    rw [addPage_old _ _ (Nat.le_of_lt_succ lm)] at b'
    exact (fresh ⟨hm.1,Nat.le_of_lt_succ lm⟩ b' a').elim
  rw [addPage_old _ _ (Nat.le_of_lt_succ li)] at a'
  rcases hm.2.eq_or_lt with rfl|lm
  · rw [addPage_last] at b'
    exact (fresh ⟨hi.1,Nat.le_of_lt_succ li⟩ a' b').elim
  rw [addPage_old _ _ (Nat.le_of_lt_succ lm)] at b'
  exact h.unique _ ⟨hi.1,Nat.le_of_lt_succ li⟩ _ ⟨hm.1,Nat.le_of_lt_succ lm⟩ _ pos a' b'

theorem Balanced.valid (h : Balanced N c b r f a p) (l : Live a x) :
    Valid c (a x).id := ⟨l,h.indexed.cap _ l⟩

theorem Balanced.move (h : Balanced N c b r f a p) (x y : ℕ) :
    Moved a (labels a p) (labels (change a x y (c+1)) (append c p a x y)) x y := by
  constructor
  · rw [labels,changed,replace_id,append,addPage_last]
    rfl
  intro z live nx ny
  rw [labels,unchanged nx ny,append,addPage_old _ _ (h.indexed.cap _ live)]
  rfl

theorem Balanced.grow (h : Balanced N c b r f a p) (av : Available a b x y) :
    Balanced N (c+1) b r f (change a x y (c+1)) (append c p a x y) := by
  have q := av.legal
  have tree := h.indexed.toArbor
  have lx := q.child.1
  obtain ⟨xy,ly⟩ := tree.below _ _ q.child
  have ne := fun eq => xy.ne (h.indexed.injective _ lx _ ly eq)
  have cat := h.catalog.grow (h.valid lx) (h.valid ly) ne
    (h.fresh x lx) (h.fresh y ly) (h.frame.combine tree q)
  have pos : 0 < c+1 := Nat.succ_pos c
  refine ⟨h.indexed.merged q,cat,?_,h.bound.trans (Nat.le_succ _),
    h.frame.merged tree q pos (h.move x y),?_,?_,?_⟩
  · have old := h.count
    have dec := tree.count_merge q pos
    omega
  · intro u lu i hi child
    obtain ⟨olda,uy⟩ := (tree.live_change q pos u).mp lu
    by_cases ux : u = x
    · subst u
      rw [changed,replace_id] at child
      exact ((cat.before hi pos child).not_ge hi.2).elim
    rw [unchanged ux uy] at child
    unfold append at child
    rcases hi.2.eq_or_lt with rfl|lt
    · rw [addPage_last] at child
      rcases child with e|e
      · exact ux (h.indexed.injective _ olda _ lx (Eq.symm e))
      exact uy (h.indexed.injective _ olda _ ly (Eq.symm e))
    rw [addPage_old _ _ (Nat.le_of_lt_succ lt)] at child
    exact h.fresh _ olda _ ⟨hi.1,Nat.le_of_lt_succ lt⟩ child
  · intro i hi free
    rcases hi.2.eq_or_lt with rfl|lt
    · refine ⟨x,(tree.live_change q pos _).mpr ⟨lx,xy.ne⟩,?_⟩
      rw [changed,replace_id]
    have old : Fresh c p i := by
      intro j hj
      have f := free j ⟨hj.1,hj.2.trans (Nat.le_succ _)⟩
      rw [append,addPage_old _ _ hj.2] at f
      exact f
    obtain ⟨u,lu,eq⟩ := h.roots _ ⟨hi.1,Nat.le_of_lt_succ lt⟩ old
    have denied := free (c+1) ⟨pos,le_rfl⟩
    rw [append,addPage_last] at denied
    have ux : u ≠ x := by rintro rfl; exact denied (.inl eq)
    have uy : u ≠ y := by rintro rfl; exact denied (.inr eq)
    exact ⟨u,(tree.live_change q pos _).mpr ⟨lu,uy⟩,by rw [unchanged ux uy,eq]⟩
  intro i hi
  unfold append
  rcases hi.2.eq_or_lt with rfl|lt
  · rw [addPage_last,heightCap,ite_eq_right (by have := h.bound; omega)]
    have left := h.height _ (h.valid lx)
    have right := h.height _ (h.valid ly)
    rw [heightCap,ite_eq_left av.upper] at left
    rw [heightCap,ite_eq_left av.lower] at right
    exact Nat.succ_le_succ (max_le left right)
  rw [addPage_old _ _ (Nat.le_of_lt_succ lt)]
  exact h.height _ ⟨hi.1,Nat.le_of_lt_succ lt⟩

end GMP.Cluster.Rake
