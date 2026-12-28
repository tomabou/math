import GMP.Near.Codec.Mask

/-!
# Marks of a row

A path row contributes one incident edge per endpoint and a final
mark at vertex one. A point row repeats its own leaf rank in every
position. Thus the same shape works for zero paths as well.
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route

abbrev Payload (k : ℕ) := ℕ × Pairs k

def arity (k : ℕ) := 2*k+1

def front {k : ℕ} (tail : Pairs k × ℕ → ℕ) (z : Pairs (k+1) × ℕ) :=
  if z.2 = 0 then z.1.1.1 else
  if z.2 = 1 then z.1.1.2 else
  let i := z.2-2
  tail (z.1.2,i)

def endpoint : (k : ℕ) → Pairs k × ℕ → ℕ
  | 0 => fun _ => 1
  | k+1 => front (endpoint k)

def token (point : Bool) (k : ℕ) (z : Store × Payload k × ℕ) :=
  if point then z.2.1.1 else
  let i := endpoint k (z.2.1.2,z.2.2)
  (mark z.1 i).1

def Proper {k : ℕ} (N : ℕ) (p : Pairs k) :=
  ∀ a ∈ Tuple.list k p, Valid (N+1) a.1 ∧ Valid (N+1) a.2

def ValidPayload {k : ℕ} (N : ℕ) (p : Payload k) :=
  Valid N p.1 ∧ Proper N p.2

def Records {k : ℕ} (x : Frame) (m : Marks) (f : Bool) (p : Payload k) :=
  ∀ j < arity k, atRank m j = token f k (x.s,p,j)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

def frontFormula {k : ℕ} {tail : Pairs k × ℕ → ℕ} (p : Formula F tail) :
    Formula F (front tail) := by fixed_formula [p]

def endpointFormula : (k : ℕ) → Formula F (endpoint k)
  | 0 => .pure .index (.lit .index 1)
  | k+1 => frontFormula (endpointFormula k)

def markValue (z : Store × ℕ) := (mark z.1 z.2).1
def markFormula : Formula F markValue := Formula.lift exprMark

def tokenFormula (point : Bool) (k : ℕ) : Formula F (token point k) := by
  change Formula F (fun z : Store × Payload k × ℕ =>
    if point then z.2.1.1 else
    let i := endpoint k (z.2.1.2,z.2.2)
    markValue (z.1,i))
  fixed_formula [endpointFormula (F := F) k,markFormula (F := F)]

end Syntax

variable {s : Store} {x : Frame} {N k b i j : ℕ} {m : Marks} {p : Pairs k}
  {y : Payload k} {f : Bool} {R : Region} {q : Code}

theorem arity_pos (k : ℕ) : 0 < arity k := Nat.succ_pos _

theorem Proper.head {v : Pairs (k+1)} (h : Proper N v) :
    Valid (N+1) v.1.1 ∧ Valid (N+1) v.1.2 := h _ (by simp [Tuple.list])

theorem Proper.tail {v : Pairs (k+1)} (h : Proper N v) : Proper N v.2 :=
  fun a mem => h a (by simp [Tuple.list,mem])

theorem Proper.endpt (h : Proper N p) (j : ℕ) : Valid (N+1) (endpoint k (p,j)) := by
  induction k generalizing j with
  | zero => exact ⟨le_rfl,Nat.succ_pos _⟩
  | succ k ih =>
    simp only [endpoint,front]
    split
    · exact h.head.1
    split
    · exact h.head.2
    exact ih h.tail _

theorem ValidPayload.rank (h : ValidPayload N y) (g : Incidence s N) (f : Bool) (j : ℕ) :
    Valid N (token f k (s,y,j)) := by
  cases f
  · exact g.start _ (h.2.endpt _)
  exact h.1

theorem Records.point (h : Records x m true y) : atRank m 0 = y.1 :=
  h 0 (arity_pos _)

theorem Proper.clear (h : Proper N p) (g : Incidence s N)
    (no : ∀ j < arity k, ¬R (mark s (endpoint k (p,j))).1) :
    Unmarked s N R (evaluate s p) := by
  induction k with
  | zero =>
    intro v _ _
    simp [odd,evaluate,Tuple.sum]
  | succ k ih =>
    have a := no 0 (arity_pos _)
    have b := no 1 (by unfold arity; omega)
    have rest : ∀ i < arity k, ¬R (mark s (endpoint k (p.2,i))).1 := by
      intro i hi
      have next := no (i+2) (by unfold arity at hi ⊢; omega)
      simpa only [endpoint,front,ite_eq_right (show i+2 ≠ 0 by omega),
        ite_eq_right (show i+2 ≠ 1 by omega),Nat.add_sub_cancel] using next
    exact (g.unmarked_path h.head.1 h.head.2 a b).add (ih h.tail rest)

theorem Records.clear (h : Records x m false y) (valid : ValidPayload x.N y)
    (g : Incidence x.s x.N) (a : ¬Touched x m (arity k) q) :
    Unmarked x.s x.N (zone x q) (evaluate x.s y.2) := by
  apply valid.2.clear g
  intro j hj hit
  apply a
  exact ⟨j,hj,by rw [h j hj]; exact hit⟩

end GMP.Near.Codec
