import GMP.Near.Prefix.Cursor

/-!
# Accounting for one inspection

Besides one unit for each as yet unvisited position of each
cursor, there is one temporary unit for locating a first witness.
-/

namespace GMP.Near.Prefix

abbrev Phase := Cursor × Pair
abbrev Output := Phase × Bool

def phase (c : Cursor) (x : ℕ) : Phase := (c,x,0)
def next (c : Cursor) (x : ℕ) : Output := (phase c x,false)
def done (c : Cursor) (p : Pair) : Output := ((c,p),true)

def pending (c : Cursor) (u : ℕ) := credit c + if u = 0 then 1 else 0

variable {E : Type}

def Progress (W : World E) (v : Span) (c : Cursor) (u : ℕ) (out : Output) :=
  Saved W v out.1.1 ∧
    if out.2 then
      Describes W.color (W.Inside v) out.1.2 ∧ credit out.1.1 ≤ pending c u
    else
      Holding W v out.1.1 out.1.2.1 ∧ pending out.1.1 out.1.2.1 < pending c u

variable {W : World E} {v : Span} {c : Cursor} {x y u : ℕ} {p : Pair}

theorem Saved.done (s : Saved W v c) (desc : Describes W.color (W.Inside v) p) :
    Progress W v c u (Prefix.done c p) :=
  ⟨s,desc,Nat.le_add_right _ _⟩

theorem Saved.skip (s : Saved W v c) (lt : c.1 < v.2)
    (none : ∀ i, ¬ W.member c.1 i) :
    Progress W v c 0 (next (Prefix.discard c) 0) := by
  refine ⟨s.discard lt none,fun x h => (Nat.succ_ne_zero x h.symm).elim,?_⟩
  have := (s.expose lt).2.1
  have := s.limit
  simp only [pending,credit,next,phase,Prefix.discard,ite_true]
  omega

theorem Saved.keep (s : Saved W v c) (lt : c.1 < v.2) (m : W.member c.1 x)
    (all : ∀ i, W.member c.1 i → W.color i = W.color x) :
    Progress W v c 0 (next (Prefix.settle c) (x+1)) := by
  have mono := fun i j a b => (all i a).trans (all j b).symm
  refine ⟨s.settle lt mono,s.held lt m,?_⟩
  have := (s.expose lt).2.1
  simp only [pending,credit,next,phase,Prefix.settle,Nat.succ_ne_zero,ite_true,ite_false]
  omega

theorem Saved.agree (s : Saved W v c) (lt : c.2.1 < v.2) (m : W.In v.1 c.2.1 x)
    (same : ∀ i, W.member c.2.1 i → W.color i = W.color x) :
    Progress W v c (x+1) (next (Prefix.extend c) (x+1)) := by
  refine ⟨s.extend lt m same,s.extended lt m,?_⟩
  have := s.limit
  simp only [pending,credit,next,phase,Prefix.extend,Nat.succ_ne_zero,ite_false]
  omega

theorem Saved.exhausted (s : Saved W v c) (held : Holding W v c u)
    (eq : (if u = 0 then c.1 else c.2.1) = c.2.2) :
    Progress W v c u (Prefix.done c (u,0)) := by
  apply s.done
  cases u with
  | zero => exact s.end_left (eq.trans s.limit)
  | succ x =>
    rw [ite_eq_right (Nat.succ_ne_zero x)] at eq
    exact s.end_right (eq.trans s.limit) (held _ rfl)

end GMP.Near.Prefix
