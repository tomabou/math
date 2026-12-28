import GMP.Time.Search.LockerSpawn

/-!
# Traversing the same inherited list at each of five new children
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

def create (_ : ℕ) (z : Work) : Run Work :=
  Cost.bind (Cost.size z.1.2) fun i => spawn (i,z)

def next (z : ℕ × Work) : Run Work := create z.1 z.2

def brood (z : Work) : Run Work := Cost.loop 5 (fun i s => next (i,s)) z

theorem next_checked : Checked Bit next := by unfold next; certify_cost [spawn_checked]
theorem brood_checked : Checked Bit brood := by certify_cost [next_checked]

noncomputable def extend (a : Site) (i : ℕ) (u : Rows) (L : List Piece) : ℕ → Rows
  | 0 => u
  | t+1 => (extend a i u L t).push (data a (i+t) (keep a (i+t) L))

noncomputable def issue (a : Site) (i : ℕ) (x : Tickets) (L : List Piece) : ℕ → Tickets
  | 0 => x
  | t+1 => keepNote (issue a i x L t) a (i+t) (keep a (i+t) L)

def fan (a : Site) (i : ℕ) (L : List Piece) (t : ℕ) : Relation :=
  fun u v => ∃ j < t, copies a (i+j) L u v

variable {u : Rows}
theorem extend_size (a : Site) (w : u.size = i) (L : List Piece) (t : ℕ) :
    (extend a i u L t).size = i+t := by
  induction t with
  | zero => exact w
  | succ t ih => rw [extend,Array.size_push,ih]; rfl

theorem extend_read (a : Site) (w : u.size = i) (L : List Piece) (t j : ℕ) :
    (extend a i u L t)[j]? = if i ≤ j ∧ j < i+t then some (data a j (keep a j L)) else u[j]? := by
  induction t with
  | zero => simp [extend]
  | succ t ih =>
    rw [extend,Array.getElem?_push,extend_size a w,ih]
    by_cases z : j = i+t
    · subst j; simp
    split_ifs <;> first | rfl | omega

attribute [local irreducible] spawn
theorem brood_steps (g : ∀ j < t, Ready a N K H n (i+j) m v r)
    (h : ∀ p ∈ L, Piece.Valid a N p) (w : u.size = i) (x : Tickets) (y : Batch) :
    ∃ y' d, Cost.loop t (fun j s => next (j,s)) (work a m v r u L x y) =
      (work a m v r (extend a i u L t) L (issue a i x L t) y',d) ∧
      Added y y' (fan a i L t) ∧
      d+y'.size+(issue a i x L t).size ≤ y.size+x.size+1+t*(18+17024*L.length) := by
  induction t with
  | zero =>
    refine ⟨y,1,rfl,⟨[],by simp,?_,?_⟩,?_⟩
    · simp
    · simp [fan]
    simp only [issue,Nat.zero_mul]
    omega
  | succ t ih =>
    obtain ⟨z,c,e,q,f⟩ := ih (fun j l => g j (Nat.lt_succ_of_lt l))
    obtain ⟨y',d,b',s,o⟩ := spawn_spec (g t (Nat.lt_succ_self _)) h
      (extend a i u L t) (issue a i x L t) z
    refine ⟨y',c+(1+d+1)+2,?_,q.join s ?_,?_⟩
    · rw [Cost.loop_succ,e]
      simp only [next,create,Cost.bind,Cost.size]
      rw [show (work a m v r (extend a i u L t) L (issue a i x L t) z).1.2.size =
        i+t from extend_size a w L t,b',extend,issue]
    · intro u v
      simp only [fan,Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left]
    rw [issue,Nat.succ_mul]
    omega

end GMP.Search.Wire.Locker

