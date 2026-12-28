import GMP.Near.Prefix.Interface

/-!
# Moving the two cursors

There is no need to splice monochromatic sublists. An invalid
record that is skipped when extending the right cursor can be
seen once more by the left cursor, which still gives linear work.
-/

namespace GMP.Near.Prefix

def covered (c : Cursor) := if c.1 = c.2.1 then c.2.1+1 else c.2.1

def settle (c : Cursor) : Cursor := (c.1,covered c,c.2.2)

def discard (c : Cursor) : Cursor := (c.1+1,covered c,c.2.2)

def extend (c : Cursor) : Cursor := (c.1,c.2.1+1,c.2.2)

variable {E : Type} {W : World E} {v : Span} {c : Cursor} {x y : ℕ}

theorem Saved.expose (s : Saved W v c) (lt : c.1 < v.2) :
    c.1 < covered c ∧ c.2.1 ≤ covered c ∧ covered c ≤ v.2 := by
  have := s.middle
  have := s.right
  unfold covered
  split <;> omega

theorem Saved.settle (s : Saved W v c) (lt : c.1 < v.2)
    (mono : ∀ i j, W.member c.1 i → W.member c.1 j → W.color i = W.color j) :
    Saved W v (Prefix.settle c) := by
  obtain ⟨pos,_,le⟩ := s.expose lt
  refine ⟨s.bounded,s.left,pos.le,le,s.limit,s.absent,?_⟩
  simp only [Prefix.settle,covered]
  split
  next eq =>
    have at_l : ∀ i, W.In v.1 (c.2.1+1) i → W.member c.1 i := by
      rintro i ⟨j,lo,hi,m⟩
      rcases (show j ≤ c.1 by omega).eq_or_lt with rfl|h
      · exact m
      exact (s.absent _ lo h i m).elim
    exact fun i j p q => mono i j (at_l i p) (at_l j q)
  exact s.uniform

theorem Saved.discard (s : Saved W v c) (lt : c.1 < v.2)
    (none : ∀ i, ¬ W.member c.1 i) : Saved W v (Prefix.discard c) := by
  have h := s.settle lt (fun i _ m => (none i m).elim)
  refine ⟨h.bounded,s.left.trans (Nat.le_succ _),(s.expose lt).1,h.right,h.limit,?_,h.uniform⟩
  intro j lo hi i m
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq|small
  · exact none i (eq ▸ m)
  exact s.absent _ lo small i m

theorem Saved.held (s : Saved W v c) (lt : c.1 < v.2) (hx : W.member c.1 x) :
    Holding W v (Prefix.settle c) (x+1) := by
  rintro y eq
  cases Nat.succ.inj eq
  exact ⟨_,s.left,(s.expose lt).1,hx⟩

theorem Saved.extend (s : Saved W v c) (lt : c.2.1 < v.2) (m : W.In v.1 c.2.1 x)
    (same : ∀ i, W.member c.2.1 i → W.color i = W.color x) : Saved W v (Prefix.extend c) := by
  have all (i) (h : W.In v.1 (c.2.1+1) i) : W.color i = W.color x :=
    h.split.elim (fun h => s.uniform i x h m) (same i)
  exact ⟨s.bounded,s.left,s.middle.trans (Nat.le_succ _),lt,s.limit,s.absent,
    fun i j p q => (all i p).trans (all j q).symm⟩

theorem Saved.extended (_s : Saved W v c) (_ : c.2.1 < v.2) (m : W.In v.1 c.2.1 x) :
    Holding W v (Prefix.extend c) (x+1) := by
  rintro y eq
  cases Nat.succ.inj eq
  exact m.extend (Nat.le_succ _)

theorem Saved.end_left (s : Saved W v c) (eq : c.1 = v.2) :
    Describes W.color (W.Inside v) (0,0) := by
  apply Describes.empty
  rintro i ⟨j,lo,hi,m⟩
  exact s.absent j lo (eq ▸ hi) i m

theorem Saved.end_right (s : Saved W v c) (eq : c.2.1 = v.2) (m : W.In v.1 c.2.1 x) :
    Describes W.color (W.Inside v) (x+1,0) :=
  .mono (m.extend s.right) fun i h => s.uniform i x (h.extend eq.ge) m

theorem Saved.either (s : Saved W v c) (lt : c.1 < v.2) (m : W.member c.1 x) :
    W.Inside v x := ⟨_,s.left,lt,m⟩

theorem Saved.other (s : Saved W v c) (lt : c.2.1 < v.2) (m : W.member c.2.1 y) :
    W.Inside v y := ⟨_,s.left.trans s.middle,lt,m⟩

end GMP.Near.Prefix
