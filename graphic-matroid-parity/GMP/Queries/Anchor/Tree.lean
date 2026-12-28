import GMP.Queries.Keys.Walk

/-!
# Scalar access to a fixed template

There are two ends per row. Each end contains a fixed tuple of
token coordinates. Templates are nested pairs, not scalar codes.
A call of select walks down one path of the template.
-/

namespace GMP.Queries.Anchor

open GMP.Cost Keys

abbrev Tuple (d : ℕ) := Tree d ℕ

def zero : (d : ℕ) → Tuple d
  | 0 => (0 : ℕ)
  | d+1 => (zero d,zero d)

def select : (d : ℕ) → Tuple d × ℕ → Run ℕ
  | 0, r => ret r.1
  | d+1, r =>
    branch (Cost.lt r.2 (2^d)) (fun _ => select d (r.1.1,r.2))
      (fun _ => Cost.bind (Cost.sub r.2 (2^d)) fun j => select d (r.1.2,j))

def tokens (d : ℕ) (x : Tuple d) := leaves d x

theorem tuple (d : ℕ) : Scalar Bit (Tuple d) := tree_scalar d .index

theorem select_expr (d : ℕ) : Expr Bit (select d) := by
  induction d with
  | zero => exact .value .index (.fst .arg)
  | succ d ih =>
    change Expr Bit (fun r : Tuple (d+1) × ℕ =>
      branch (Cost.lt r.2 (2^d)) (fun _ => select d (r.1.1,r.2))
        (fun _ => Cost.bind (Cost.sub r.2 (2^d)) fun j => select d (r.1.2,j)))
    exact .branch (.idx .lt (.snd .arg) (.lit .index (2^d)))
      (.input (.pair (.fst (.fst .arg)) (.snd .arg)) ih)
      (.bind (.idx .sub (.snd .arg) (.lit .index (2^d)))
        (.input (.pair (.snd (.fst (.fst .arg))) (.snd .arg)) ih))

theorem tokens_length (d : ℕ) (x : Tuple d) : (tokens d x).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (tokens d x.1 ++ tokens d x.2).length = _
    rw [List.length_append,ih,ih,pow_succ,Nat.mul_two]

theorem select_cost (d : ℕ) (x : Tuple d) (i : ℕ) :
    (select d (x,i)).2 ≤ 4*d := by
  induction d generalizing i with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [select,branch,Cost.lt,Cost.bind,Cost.sub,decide_eq_true_eq,Nat.mul_succ]
    split
    · have := ih x.1 i; omega
    · have := ih x.2 (i-2^d); omega

theorem select_spec (d : ℕ) (x : Tuple d) (i : ℕ) (l : i < 2^d) :
    (tokens d x)[i]? = some (select d (x,i)).1 := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by rw [pow_zero] at l; omega
    subst i
    rfl
  | succ d ih =>
    rw [pow_succ,Nat.mul_two] at l
    change (tokens d x.1 ++ tokens d x.2)[i]? = _
    simp only [select,branch,Cost.lt,Cost.bind,Cost.sub,decide_eq_true_eq]
    split
    · next h =>
        rw [List.getElem?_append_left (by rw [tokens_length]; exact h)]
        exact ih x.1 i h
    · next h =>
      rw [List.getElem?_append_right (by rw [tokens_length]; omega),tokens_length]
      exact ih _ _ (by omega)

theorem token_iff {d x a} : a ∈ tokens d x ↔ ∃ i < 2^d, (select d (x,i)).1 = a := by
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := List.mem_iff_getElem.mp h
    have j := (tokens_length d x) ▸ m
    refine ⟨i,j,?_⟩
    have v := select_spec d x i j
    rwa [List.getElem?_eq_getElem m,Option.some.injEq,e,eq_comm] at v
  · rintro ⟨i,m,rfl⟩
    exact List.mem_of_getElem? (select_spec d x i m)

def Within (d : ℕ) (x : Tuple d) (L : ℕ) := ∀ a ∈ tokens d x, a < L

theorem within_iff {d : ℕ} {x : Tuple (d+1)} {L : ℕ} :
    Within (d+1) x L ↔ Within d x.1 L ∧ Within d x.2 L := List.forall_mem_append

end GMP.Queries.Anchor
