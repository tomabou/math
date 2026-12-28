import GMP.Queries.Digit.Reduction

/-!
# Corrections by changes of relative order

An uninterrupted piece of a tour can be relocated. A test token inside
that piece preserves every comparison with the piece. A test token
outside it is on one side of every member at each date.
-/

namespace GMP.Tour

open GMP.Queries.Digit

variable {T E : Type} {p q : T → ℕ} {here : T → Prop} {u v z : T}

def between (a len i : ℕ) := a ≤ i ∧ i < a+len

structure Piece (p q : T → ℕ) (here : T → Prop) where
  old : ℕ
  new : ℕ
  len : ℕ
  translate : ∀ x, here x → (between old len (p x) ∨ between new len (q x)) →
    q x + old = p x + new

def Together (p q : T → ℕ) (here : T → Prop) (u v : T) :=
  here u ∧ here v ∧ ∃ c : Piece p q here,
    between c.old c.len (p u) ∧ between c.old c.len (p v)

def cmp (rev : Bool) (i j : ℕ) : Bit :=
  if rev then (if j < i then 1 else 0) else (if i < j then 1 else 0)

theorem cmp_eq {i j k l : ℕ} (rev : Bool) (a : i < j ↔ k < l) (b : j < i ↔ l < k) :
    cmp rev i j = cmp rev k l := by simp [cmp,a,b]

theorem Together.diff (a : Together p q here u v) (hz : here z)
    (rev : Bool) : cmp rev (p z) (p u) + cmp rev (q z) (q u) =
      cmp rev (p z) (p v) + cmp rev (q z) (q v) := by
  obtain ⟨hu,hv,c,bu,bv⟩ := a
  have tu := c.translate _ hu (.inl bu)
  have tv := c.translate _ hv (.inl bv)
  by_cases r : between c.old c.len (p z) ∨ between c.new c.len (q z)
  · have tz := c.translate _ hz r
    have l : cmp rev (p z) (p u) = cmp rev (q z) (q u) := cmp_eq _ (by omega) (by omega)
    have k : cmp rev (p z) (p v) = cmp rev (q z) (q v) := cmp_eq _ (by omega) (by omega)
    rw [l,k,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]
  · unfold between at *
    exact congrArg₂ (· + ·) (cmp_eq _ (by omega) (by omega)) (cmp_eq _ (by omega) (by omega))

def test (rev : Bool) (p : T → ℕ) (xs : List T) (u : T) :=
  (xs.map fun x => cmp rev (p x) (p u)).sum

theorem Together.tests (a : Together p q here u v) (rev : Bool) {xs : List T}
    (ok : ∀ x ∈ xs, here x) :
    test rev p xs u + test rev q xs u = test rev p xs v + test rev q xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    specialize ih ok.2
    simp only [test,List.map_cons,List.sum_cons] at *
    rw [add_add_add_comm,a.diff ok.1,ih,add_add_add_comm]

/-- A vertex has one token, a tree edge two, a dummy none. -/
def query (rev : Bool) (p : T → ℕ) (xs ys : List T) :=
  (ys.map (test rev p xs)).sum

theorem compare_group (rev : Bool) {xs l r : List T} (ok : ∀ x ∈ xs, here x)
    (h : List.Forall₂ (Together p q here) l r) :
    query rev p xs l + query rev q xs l = query rev p xs r + query rev q xs r := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [query,List.map_cons,List.sum_cons] at *
    rw [add_add_add_comm,a.tests rev ok,ih,add_add_add_comm]

def cross (rev : Bool) (p : T → ℕ) (xs : List T)
    (tokens : E → List T × List T) (e : E) :=
  query rev p xs (tokens e).1 + query rev p xs (tokens e).2

structure Classes (p q : T → ℕ) (here : T → Prop) (s : List E)
    (tokens : E → List T × List T) (ends : E → ℕ × ℕ) where
  rep : ℕ → List T
  left : ∀ e ∈ s, List.Forall₂ (Together p q here) (tokens e).1 (rep (ends e).1)
  right : ∀ e ∈ s, List.Forall₂ (Together p q here) (tokens e).2 (rep (ends e).2)

variable {s : List E} {tokens : E → List T × List T} {ends : E → ℕ × ℕ}

def Classes.potential (C : Classes p q here s tokens ends)
    (rev : Bool) (xs : List T) (i : ℕ) :=
  query rev p xs (C.rep i) + query rev q xs (C.rep i)

theorem Classes.law (C : Classes p q here s tokens ends) (rev : Bool)
    {xs : List T} (ok : ∀ x ∈ xs, here x) (e : E) (he : e ∈ s) :
    cross rev q xs tokens e = cross rev p xs tokens e +
      C.potential rev xs (ends e).1 + C.potential rev xs (ends e).2 := by
  unfold cross potential
  rw [← compare_group rev ok (C.left e he),← compare_group rev ok (C.right e he)]
  generalize query rev p xs (tokens e).1 = a
  generalize query rev p xs (tokens e).2 = b
  generalize query rev q xs (tokens e).1 = c
  generalize query rev q xs (tokens e).2 = d
  calc
    c + d = 0 + 0 + (c+d) := by simp
    _ = (a+a) + (b+b) + (c+d) := by simp only [CharTwo.add_self_eq_zero]
    _ = _ := by ac_rfl

theorem Classes.reduction (C : Classes p q here s tokens ends) (rev : Bool)
    {xs : List T} (ok : ∀ x ∈ xs, here x)
    {F N d : ℕ} (pos : 0 < F) (cover : N ≤ F^d)
    (names : ∀ i ∈ s, (ends i).1 < N ∧ (ends i).2 < N) :
    Valid F N d s (C.potential rev xs) (cross rev q xs tokens)
      (cross rev p xs tokens) (reduce F N d ends s) :=
  reduce_spec pos cover ends s names (C.law rev ok)

end GMP.Tour
