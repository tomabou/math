import GMP.Near.Codec.Loaded

/-!
# Matching ordinary and small first-coordinate lists
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Visit GMP.Near.Route GMP.Near.Typed

def Open {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Code) :=
  f = false → ¬Small f x a p

def Big {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Code) :=
  Used f x a p ∧ Open f x a p

def Tiny {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Code) :=
  Used f x a p ∧ Small f x a p

def First {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Host) :=
  Scanned x a.1 (arity k) p ∧ Used f x a (cell x p)

def Ordinary {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Host) :=
  First f x a p ∧ Open f x a (cell x p)

def Early {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Host) :=
  First f x a p ∧ Small f x a (cell x p)

def column {k : ℕ} (x : Frame) (f : Bool) (a : Entry k) (p : Host) :=
  code f k (x,a,cell x p)

def source {k : ℕ} (x : Frame) (f : Bool) (a : Entry k) (p : Host) :=
  listId p (column x f a p)

def valueAt {k : ℕ} (x : Frame) (f : Bool) (b : Entry k) (p : Host) (w : ℕ) :=
  mode f x (cell x p) w (column x (!f) b p)

variable {x : Frame} {R K k i j : ℕ} {a b : Entry k} {f : Bool} {p q : Host} {w : Code}

theorem first_hit (h : Sound x R K) (r : Loaded x R f a) (s : Loaded x R (!f) b)
    (same : a.1.1 = b.1.1) : ∃ p, First f x a p ∧ First (!f) x b p := by
  cases f
  · exact r.index.meet s.index h.toReady same s.trace.point
  obtain ⟨p,m,n⟩ := s.index.meet r.index h.toReady same.symm r.trace.point
  exact ⟨p,n,m⟩

theorem split_size (f : Bool) (x : Frame) (a b : Entry k) (p : Code) :
    (Open f x a p ∧ Open (!f) x b p) ∨ (Small f x a p ∧ Small (!f) x b p) := by
  by_cases both : Open f x a p ∧ Open (!f) x b p
  · exact .inl both
  right
  unfold Open at both
  cases f
  · have z : Small false x a p := by simpa using both
    exact ⟨z,z.terminal⟩
  have z : Small false x b p := by simpa using both
  exact ⟨z.terminal,z⟩

theorem first_cover (h : Sound x R K) (r : Loaded x R f a) (s : Loaded x R (!f) b)
    (same : a.1.1 = b.1.1) :
    (∃ p, Ordinary f x a p ∧ Ordinary (!f) x b p) ∨
      ∃ p, Early f x a p ∧ Early (!f) x b p := by
  obtain ⟨p,m,n⟩ := first_hit h r s same
  rcases split_size f x a b (cell x p) with normal|small
  · exact .inl ⟨p,⟨m,normal.1⟩,n,normal.2⟩
  exact .inr ⟨p,⟨m,small.1⟩,n,small.2⟩

theorem first_sound (h : Sound x R K) (r : Loaded x R f a) (s : Loaded x R (!f) b)
    (m : Ordinary f x a p) (n : Ordinary (!f) x b q) (hi : i < 32)
    (eq : source x f a p = listId q i) :
    a.1.1 = b.1.1 ∧ flag (valueAt x f b q i = true) = effect x f a.2 b.2 := by
  obtain ⟨same,rfl,rfl⟩ := m.1.1.2.complete n.1.1.2 (code_lt f k x a (cell x p)) hi eq
  exact ⟨same,code_bit h m.1.1.2.2.2.1 r s m.1.2 n.1.2 m.2 n.2⟩

theorem early_sound (m : Early f x a p) (n : Early (!f) x b q)
    (eq : cell x p = cell x q) : a.1.1 = b.1.1 := by
  have own := m.1.1.2.2.2.2
  rw [eq] at own
  exact own.symm.trans n.1.1.2.2.2.2

end GMP.Near.Codec
