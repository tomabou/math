import GMP.Time.Search.RoutesAt
import GMP.Near.Fork

/-!
# The order of the one-hole regions

A region is allowed to be empty. Such slots are padding and receive
no occurrence. With a fixed upper node, cutting a larger subtree out
raises the second digit of the progress measure. Moving down the
upper node raises its first digit. Both digits are bounded by the
height of the physical hierarchy plus one.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry

def underneath (s : Store) (K u v : ℕ) :=
  v = 0 ∨ Valid K v ∧ ancestor s u v

structure Good (s : Store) (K : ℕ) (p : Shape) : Prop where
  top : Valid K p.1
  bottom : underneath s K p.1 p.2

def Large (s : Store) (p : Shape) := ∃ e f, e < f ∧ region s p e ∧ region s p f

def digit (s : Store) (H v : ℕ) :=
  if v = 0 then 0 else H + 1 - (node s v).depth

def height (s : Store) (H : ℕ) (p : Shape) :=
  (node s p.1).depth*(H+2) + digit s H p.2

def roof (H : ℕ) := (H+1)*(H+2)

def intervalLength (s : Store) (u : ℕ) :=
  (node s u).past - (node s u).first

def volume (s : Store) (p : Shape) := intervalLength s p.1 - intervalLength s p.2

variable {s : Store} {N K H u v w z e f : ℕ} {p a b : Shape}

theorem Good.bounded (h : Good s K p) : Bounded K p := by
  refine ⟨h.top.2,?_⟩
  rcases h.bottom with r|⟨q,_⟩
  · exact r.trans_le (Nat.zero_le _)
  exact q.2

theorem digit_bound (s : Store) (H v : ℕ) : digit s H v < H+2 := by
  unfold digit
  split <;> omega

theorem Good.whole (h : Valid K u) (s : Store) : Good s K (u,0) := ⟨h,.inl rfl⟩

theorem Good.range (g : Good s K p) (l : GMP.Near.Physical s N K H)
    (a : region s p e) : Valid N e := l.valid g.top a.1

theorem null (s : Store) (u e : ℕ) : ¬ region s (u,u) e := fun a => a.2 a.1

theorem Large.ne (h : Large s p) : p.1 ≠ p.2 := by
  obtain ⟨e,_,_,a,_⟩ := h
  intro eq
  have same : owns s p.2 e := eq ▸ a.1
  exact a.2 same

theorem Large.exists (h : Large s p) : ∃ e, region s p e := by
  obtain ⟨_,_,_,a,_⟩ := h
  exact ⟨_,a⟩

theorem not_large (h : ¬ Large s p) (a : region s p e) (b : region s p f) : e = f := by
  rcases lt_trichotomy e f with lt|same|gt
  · exact (h ⟨_,_,lt,a,b⟩).elim
  · exact same
  exact (h ⟨_,_,gt,b,a⟩).elim

variable (l : GMP.Near.Physical s N K H)
include l

theorem full (u e : ℕ) : region s (u,0) e ↔ owns s u e :=
  ⟨And.left,fun a => ⟨a,owns_zero l.toLayout _⟩⟩

theorem singleton (small : u ≤ N) (e f : ℕ) (a : region s (u,v) e) (b : region s (u,v) f) :
    e = f := leaf_unique l.toLayout small a.1 b.1

theorem branching (h : Large s p) : N < p.1 := by
  obtain ⟨e,f,lt,a,b⟩ := h
  exact lt_of_not_ge fun le => lt.ne (leaf_unique l.toLayout le a.1 b.1)

theorem shorter (g : Good s K p) : height s H p < roof H := by
  have le := Nat.mul_le_mul_right (H+2) (l.height _ g.top)
  have d := digit_bound s H p.2
  rw [height,roof,Nat.succ_mul]
  omega

theorem descends (g : Good s K p) (h : Good s K a) (anc : ancestor s p.1 a.1)
    (ne : p.1 ≠ a.1) : height s H p < height s H a := by
  have le := Nat.mul_le_mul_right (H+2)
    (show (node s p.1).depth+1 ≤ (node s a.1).depth from l.deeper g.top h.top anc ne)
  have d := digit_bound s H p.2
  rw [Nat.succ_mul] at le
  unfold height
  omega

theorem widens (hv : underneath s K w v) (hw : Valid K w)
    (ne : w ≠ v) (u : ℕ) : height s H (u,v) < height s H (u,w) := by
  have depth := l.height _ hw
  have pos := Nat.ne_of_gt hw.1
  simp only [height,digit,pos,ite_false]
  rcases hv with rfl|⟨ok,anc⟩
  · simp; omega
  have lt := l.deeper hw ok anc ne
  split <;> omega

theorem height_bound (g : Good s K p) :
    height s H p + 1 ≤ roof H := shorter l g

end GMP.Search.Parcel

