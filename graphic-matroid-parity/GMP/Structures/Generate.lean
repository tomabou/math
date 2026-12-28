import GMP.Structures.Stream
import GMP.Reduction.Array.Base

/-!
# Building a scalar array from a subroutine

The generator can perform arbitrary checked work on its own state,
including searches. Only for the indices actually visited does its
specification need to show that this state is restored. There is
no extra operation for reading a whole table.
-/

namespace GMP.Structures.Generation

open GMP.Cost GMP.Structures.Mutations GMP.Reduction.ArrayCode

variable {A B E F S : Type}

abbrev WithState (E A B : Type) := E × A → Run (E × B)
abbrev Generator (E A : Type) := WithState E ℕ A
abbrev State (E A : Type) := (ℕ × E) × Array A

def writeAt (p : Generator E A) (i : ℕ) (x : State E A) : Run (State E A) :=
  Cost.bind (frame p (((x.1.1,i),x.2),x.1.2,i)) fun r =>
  Cost.edit ((r.1.1.1,r.2.1),r.1.2) r.1.1.2 r.2.2

def fill (p : Generator E A) (b : A) (s : ℕ × E) : Run (E × Array A) :=
  Cost.bind (extend s s.1 b) fun a =>
  let z := loop a.1.1 (writeAt p) a
  ((z.1.1.2,z.1.2),z.2)

def read (b : A) : Read (Array A) A := fun s => Cost.read s.1 s.2 b

def Reads (s : Array A) (n : ℕ) (g : ℕ → A) :=
  s.size = n ∧ ∀ i < n, s[i]? = some (g i)

variable {p : Generator E A} {n c : ℕ} {e : E} {g : ℕ → A} {s : Array A}

theorem fill_checked [Field F] [DecidableEq F] (a : Scalar F A)
    (k : Checked F p) (b : A) : Checked F (fill p b) := by certify_cost

theorem read_expr [Field F] [DecidableEq F] (a : Scalar F A) (b : A) :
    Expr F (read b) := by certify_cost

theorem Reads.get (a : Reads s n g) (b : A) (i : ℕ) (h : i < n) :
    (read b (s,i)).1 = g i := by
  simp [read,Cost.read,a.2 _ h]

theorem Reads.collect (a : Reads s n g) (b : A) :
    Mutations.collect (read b) s n = (↑((List.range n).map g) : Multiset A) := by
  unfold Mutations.collect
  congr 1
  exact List.map_congr_left (fun i h => a.get b i (List.mem_range.mp h))

def Calls (p : Generator E A) (e : E) (n : ℕ) (g : ℕ → A) (c : ℕ) :=
  ∀ i < n, (p (e,i)).1 = (e,g i) ∧ (p (e,i)).2 ≤ c

theorem Calls.spec (a : Calls p e n g c) (b : A) :
    let z := fill p b (n,e)
    z.1.1 = e ∧ Reads z.1.2 n g ∧ z.2 ≤ 3+n*(c+7) := by
  let P := fun i (s : State E A) =>
    s.1 = (n,e) ∧ s.2.size = n ∧ ∀ j < i, s.2[j]? = some (g j)
  have init : P 0 ((n,e),Array.replicate n b) := by simp [P]
  have step (i) (hi : i < n) (s : State E A) (old : P i s) :
      P (i+1) (writeAt p i s).1 ∧ (writeAt p i s).2 ≤ c+2 := by
    obtain ⟨eq,l⟩ := a i hi
    simp only [writeAt,Cost.bind,frame,Cost.edit,Cost.write,old.1,eq]
    refine ⟨⟨rfl,by simp [old.2.1],?_⟩,by omega⟩
    intro j hj
    dsimp only
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · simpa [ne_of_gt h] using old.2.2 j h
    · simp [old.2.1,hi]
  obtain ⟨ok,tm⟩ := loop_bound P init step
  refine ⟨congrArg Prod.snd ok.1,ok.2,?_⟩
  simp only [fill,Cost.bind,extend,alloc]
  ring_nf at tm ⊢
  omega

def via (r : Read E A) (f : WithState B A S) : Generator (E × B) S :=
  fun x =>
  Cost.bind (r (x.1.1,x.2)) fun a =>
  let z := frame f (x.1.1,x.1.2,a)
  (((z.1.1,z.1.2.1),z.1.2.2),z.2)

theorem via_checked [Field F] [DecidableEq F] {r : Read E A} {f : WithState B A S}
    (h : Expr F r) (k : Checked F f) : Checked F (via r f) := by certify_cost

end GMP.Structures.Generation
