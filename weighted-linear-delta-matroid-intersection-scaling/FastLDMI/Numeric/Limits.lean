import FastLDMI.Numeric.Requests

/-!
# Scanning the incident lengths

An absent bound represents infinity. A single scan per vertex finds the
minimum of an external ceiling, if any, and all incident lengths. None of
the proofs recording an edge that realizes a bound are read by the program.
-/

namespace FastLDMI.Numeric.Tree

variable {T V : Type} [DecidableEq V]

def pushBound (n : ℕ) : Option ℕ → Option ℕ
  | none => some n
  | some m => some (if n ≤ m then n else m)

def limit (B : Tree T V) (ceiling : Option ℕ) (order : List V) (v : V) : Option ℕ :=
  order.foldr (fun e a => if e ∈ B.incident v then pushBound (B.len e) a else a) ceiling

def source (B : Tree T V) (ceiling : Option ℕ) (order : List V) (v : V) (n : ℕ) :=
  ceiling = some n ∨ ∃ e ∈ order, e ∈ B.incident v ∧ B.len e = n

structure Least (p : ℕ → Prop) (a : Option ℕ) : Prop where
  hit : ∀ k, a = some k → p k
  bound : ∀ n, p n → ∃ k, a = some k ∧ k ≤ n

theorem Least.push {p : ℕ → Prop} {a : Option ℕ} (s : Least p a) (n : ℕ) :
    Least (fun k => p k ∨ n = k) (pushBound n a) := by
  cases a with
  | none =>
    have empty : ∀ k, ¬ p k := by
      intro k h
      obtain ⟨_,e,_⟩ := s.bound k h
      cases e
    constructor
    · intro k h
      exact Or.inr (Option.some.inj h)
    · intro m h
      simp only [empty m,false_or] at h
      exact ⟨n,rfl,h.le⟩
  | some a =>
    have h := s.hit a rfl
    have below (k) (hk : p k) : a ≤ k := by
      obtain ⟨w,e,l⟩ := s.bound k hk
      exact (Option.some.inj e).le.trans l
    constructor
    · intro k e
      simp only [pushBound,Option.some.injEq] at e
      split at e <;> grind
    · intro m hm
      refine ⟨_,rfl,?_⟩
      rcases hm with hm|rfl
      · have := below m hm
        split <;> omega
      · split <;> omega

variable (B : Tree T V) (ceiling : Option ℕ) (order : List V) (v : V)

theorem least_limit : Least (B.source ceiling order v) (B.limit ceiling order v) := by
  induction order with
  | nil =>
    exact ⟨fun _ h => Or.inl h,fun k h => ⟨k,by simpa [source,limit] using h,le_rfl⟩⟩
  | cons e es ih =>
    rw [limit,List.foldr_cons]
    split
    next he =>
      have eq : B.source ceiling (e::es) v =
          fun n => B.source ceiling es v n ∨ B.len e = n := by
        funext n
        apply propext
        simp only [source,List.mem_cons]
        grind
      rw [eq]
      exact ih.push _
    next he =>
      have eq : B.source ceiling (e::es) v = B.source ceiling es v := by
        funext n
        apply propext
        simp only [source,List.mem_cons]
        grind
      rw [eq]
      exact ih

variable {B ceiling order v} {n : ℕ}

def Proper (ceiling : Option ℕ) := ∀ n, ceiling = some n → 0 < n

theorem Proper.limit (c : Proper ceiling) (p : B.Positive) (order : List V) (v : V) :
    Proper (B.limit ceiling order v) := by
  intro n h
  rcases (B.least_limit _ _ _).hit _ h with e|⟨e,_,mem,rfl⟩
  · exact c _ e
  · exact p _ ((B.mem_incident _ _).mp mem).1

theorem limit_eq_one (p : B.Positive) (order : List V) (v : V) :
    B.limit (some 1) order v = some 1 := by
  have l := B.least_limit (some 1) order v
  obtain ⟨k,e,h⟩ := l.bound 1 (Or.inl rfl)
  have c : Proper (some 1) := by simp [Proper]
  have := c.limit p order v k e
  exact e.trans (congrArg some (by omega))

theorem limit_finite (sh : B.Shape) (all : ∀ e, e ∈ order)
    (hv : v ∈ B.verts) (none : B.limit ceiling order v = Option.none) : B.verts.card = 1 := by
  by_contra h
  obtain ⟨e,he⟩ := Finset.card_pos.mp (sh.degree_pos h hv)
  obtain ⟨_,k,_⟩ := (B.least_limit ceiling order v).bound _
    (Or.inr ⟨e,all _,he,rfl⟩)
  rw [none] at k
  cases k

end FastLDMI.Numeric.Tree
