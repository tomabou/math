import FastLDMI.Blocking.Independent

/-!
Weighted disjoint sets for a system of one- and two-coordinate
equations. A parent link means that the current coordinate equals
the stored multiplier times its parent. A frozen root is forced to
zero. The search is bounded by the binary length of the index range.
-/

namespace FastLDMI.Blocking.Sparse

abbrev Cell (X K : Type) := ℕ × Bool × Option (X × K)
abbrev Store (X K : Type) := X → Cell X K

variable {X K : Type} [Field K]

def blank : Store X K := fun _ => (1,false,none)

def Head (T : Store X K) (r : X) := (T r).2.2 = none

inductive Path (T : Store X K) : X → X → K → ℕ → Prop where
  | self {r} (h : Head T r) : Path T r r 1 0
  | step {x y r a b k} (h : (T x).2.2 = some (y,b)) (p : Path T y r a k) :
      Path T x r (b*a) (k+1)

def Maps (T : Store X K) (x r : X) := ∃ a k, Path T x r a k

structure Fit (T : Store X K) : Prop where
  walk : ∀ x, ∃ r a k, Path T x r a k ∧ a ≠ 0 ∧ 2^k ≤ (T r).1
  size : ∀ r, Head T r → ∃ S : Finset X, (T r).1 ≤ S.card ∧ ∀ x ∈ S, Maps T x r

def Legal (T : Store X K) (z : X → K) := ∀ x,
  match (T x).2.2 with
    | none => (T x).2.1 = true → z x = 0
    | some (y,b) => z x = b * z y

def scale (T : Store X K) (r : X) (a : K) := if (T r).2.1 then 0 else a

def find (T : Store X K) : ℕ → X → X × K
  | 0,x => (x,0)
  | k+1,x => match (T x).2.2 with
    | none => (x,if (T x).2.1 then 0 else 1)
    | some (y,b) => let t := find T k y; (t.1,b*t.2)

variable {T : Store X K} {x r s : X} {a b : K} {k n : ℕ} {z : X → K}

theorem fit_blank [DecidableEq X] : Fit (blank : Store X K) where
  walk x := ⟨x,1,0,.self rfl,one_ne_zero,le_rfl⟩
  size r _ := ⟨{r},by simp [blank],by simp [Maps]; exact ⟨1,0,.self rfl⟩⟩

theorem Path.head (p : Path T x r a k) : Head T r := by
  induction p with
  | self h => exact h
  | step _ _ ih => exact ih

theorem Path.done (p : Path T x r a k) (h : Head T x) : r = x ∧ a = 1 ∧ k = 0 := by
  cases p with
  | self => simp
  | step e _ => simp [Head,e] at h

theorem Path.eval (p : Path T x r a k) (h : k < n) : find T n x = (r,scale T r a) := by
  induction p generalizing n with
  | @self r head =>
    cases n with
    | zero => omega
    | succ n => rw [find,show (T r).2.2 = none from head]; rfl
  | @step x y r a b k e p ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [find,e,ih (n := n) (by omega)]
      unfold scale; split <;> simp

theorem Path.unique (p : Path T x r a k) (q : Path T x s b n) : r = s := by
  have e := (p.eval (n := k+n+1) (by omega)).symm.trans (q.eval (by omega))
  exact congrArg Prod.fst e

theorem Legal.root (h : Legal T z) (r : X) (e : Head T r) (u : (T r).2.1) : z r = 0 := by
  have q := h r
  rw [show (T r).2.2 = none from e] at q
  exact q u

theorem Legal.along (h : Legal T z) (p : Path T x r a k) : z x = scale T r a * z r := by
  induction p with
  | @self r head =>
    unfold scale
    split
    · rename_i ht; simp [h.root r head ht]
    simp
  | @step x y r a b k e p ih =>
    have q := h x
    rw [e] at q
    change z x = b * z y at q
    rw [q,ih]
    unfold scale; split <;> simp [mul_assoc]

theorem Fit.depth [Fintype X] (h : Fit T) (x : X) (N : ℕ) (size : Fintype.card X ≤ N) :
    ∃ r a k, Path T x r a k ∧ a ≠ 0 ∧ k ≤ N.log2 := by
  obtain ⟨r,a,k,p,nz,le⟩ := h.walk x
  obtain ⟨S,hs,_⟩ := h.size r p.head
  have bound := le.trans (hs.trans ((Finset.card_le_univ S).trans size))
  have pos : 0 < N := lt_of_lt_of_le (by positivity) bound
  exact ⟨_,_,_,p,nz,(Nat.le_log2 pos.ne').mpr bound⟩

variable [Fintype X] {N : ℕ}

def representative (N : ℕ) (T : Store X K) := find T (N.log2+1)

def assign (N : ℕ) (T : Store X K) (u : X → K) (x : X) :=
  let d := representative N T x
  d.2 * u d.1

theorem Fit.resolve (h : Fit T) (size : Fintype.card X ≤ N) (x : X) :
    let d := representative N T x
    Head T d.1 ∧ (∀ z, Legal T z → z x = d.2 * z d.1) ∧
    (d.2 ≠ 0 → (T d.1).2.1 = false) := by
  obtain ⟨r,a,k,p,nz,le⟩ := h.depth x N size
  simp only [representative,p.eval (Nat.lt_succ_of_le le)]
  exact ⟨p.head,fun z w => w.along p,by unfold scale; split <;> simp_all⟩

theorem Fit.legal_assign (h : Fit T) (size : Fintype.card X ≤ N) (u : X → K) :
    Legal T (assign N T u) := by
  intro x
  obtain ⟨r,a,k,p,_,le⟩ := h.depth x N size
  cases p with
  | self head =>
    rw [show (T x).2.2 = none from head]
    intro eq
    simp [assign,representative,(Path.self head).eval (n := N.log2+1) (by omega),scale,eq]
  | @step x y r a b k e p =>
    rw [e]
    simp only [assign,representative,(Path.step e p).eval (n := N.log2+1) (by omega),
      p.eval (n := N.log2+1) (by omega)]
    unfold scale; split <;> simp [mul_assoc]

end FastLDMI.Blocking.Sparse
