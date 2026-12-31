import NR53.FirstNonzero

/-! Lexicographic pivots never move leading positions backwards.
A projective equality certified before the pivot remains valid after it. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}

section
variable [DecidableEq F] {m : Panel F}

structure Lex (m : Panel F) (r a b x y : ℕ) : Prop where
  left : a < r
  right : b < r
  fst : a = lead r (column m x)
  snd : b = lead r (wedge (column m x) (column m y) a)

variable (l : Lex m r a b x y)
include l

theorem Lex.nonzero :
    atEntry m a x * atEntry m b y - atEntry m b x * atEntry m a y ≠ 0 := by
  have u := l.right
  rw [l.snd] at u
  change wedge (column m x) (column m y) a b ≠ 0
  rw [l.snd]
  exact lead_hit u

theorem Lex.different : a ≠ b := by
  rintro rfl
  exact l.nonzero (sub_self _)

theorem Lex.replace {k : ℕ} (h : Same r (column m k) (column m x)) :
    Lex m r a b k y := by
  obtain ⟨z,hz,e⟩ := h
  refine ⟨l.left,l.right,?_,?_⟩
  · apply le_antisymm
    · refine (le_lead _ _ _).mpr ⟨l.left.le,fun i hi => ?_⟩
      rw [e _ (hi.trans l.left),before (hi.trans_eq l.fst),mul_zero]
    · have := l.left
      rw [l.fst] at this
      apply le_of_not_gt
      intro bad
      have u := before bad
      rw [e _ l.left,l.fst] at u
      exact mul_ne_zero hz (lead_hit this) u
  · have q (i) (hi : i < r) :
        wedge (column m k) (column m y) a i =
          z * wedge (column m x) (column m y) a i := by
      rw [wedge,wedge,e _ l.left,e _ hi];ring
    apply le_antisymm
    · refine (le_lead _ _ _).mpr ⟨l.right.le,fun i hi => ?_⟩
      rw [q _ (hi.trans l.right),before (hi.trans_eq l.snd),mul_zero]
    · apply le_of_not_gt
      intro bad
      have u := before bad
      rw [q _ l.right] at u
      exact mul_ne_zero hz l.nonzero u

theorem Lex.later (e : j < w) : lead r (column m j) ≤
    lead r (column (pivot m r w a b x y) j) := by
  refine (le_lead _ _ _).mpr ⟨lead_bound r _,fun i hi => ?_⟩
  have v := hi.trans_le (lead_bound r _)
  have z : atEntry m i j = 0 := before (f := column m j) hi
  have first : (atEntry m i x * atEntry m b y - atEntry m b x * atEntry m i y) = 0 ∨
      atEntry m a j = 0 := by
    by_cases ai : a ≤ i
    · exact Or.inr (before (f := column m j) (ai.trans_lt hi))
    left
    have hx : atEntry m i x = 0 := before (f := column m x) ((not_le.mp ai).trans_eq l.fst)
    by_cases bi : b ≤ i
    · have hx' : atEntry m b x = 0 := before (f := column m x) ((bi.trans_lt (not_le.mp ai)).trans_eq l.fst)
      simp [hx,hx']
    have v : atEntry m a x * atEntry m i y - atEntry m i x * atEntry m a y = 0 :=
      before (f := wedge (column m x) (column m y) a) ((not_le.mp bi).trans_eq l.snd)
    have nz : atEntry m a x ≠ 0 := by
      change column m x a ≠ 0
      rw [l.fst]
      exact lead_hit (l.fst ▸ l.left)
    rw [hx,zero_mul,sub_zero] at v
    simp [hx,(mul_eq_zero.mp v).resolve_left nz]
  have second : (atEntry m a x * atEntry m i y - atEntry m i x * atEntry m a y) = 0 ∨
      atEntry m b j = 0 := by
    by_cases bi : b ≤ i
    · exact Or.inr (before (f := column m j) (bi.trans_lt hi))
    exact Or.inl (before (f := wedge (column m x) (column m y) a) ((not_le.mp bi).trans_eq l.snd))
  rw [column,at_pivot m v e l.left l.right,z]
  rcases first with f|f <;> rcases second with g|g <;> simp [f,g]

theorem Lex.same (v : i < w) (t : j < w) (h : Same r (column m i) (column m j)) :
    Same r (column (pivot m r w a b x y) i) (column (pivot m r w a b x y) j) := by
  obtain ⟨z,p,u⟩ := h
  refine ⟨z,p,fun k e => ?_⟩
  unfold column at *
  rw [at_pivot m e v l.left l.right,at_pivot m e t l.left l.right,
    u _ e,u _ l.left,u _ l.right]
  ring

end

/-! Combining a pivot with a possible flush preserves every
scalar observation. The two pivot rows become zero, as do old dead rows. -/
section

def commit (m : Panel F) (r w a b x y : ℕ) (now : Bool) : Panel F :=
  let n := pivot m r w a b x y
  if now then flush n r w else n

theorem count (m : Panel F) (r w a b x y : ℕ) (now : Bool) :
    (commit m r w a b x y now).1 = if now then 0 else m.1 + 2 := by
  cases now <;> rfl

variable {m : Panel F} {now : Bool}

theorem at_commit (u : i < r) (v : j < w) :
    atEntry (commit m r w a b x y now) i j = atEntry (pivot m r w a b x y) i j := by
  cases now
  · rfl
  · exact at_flush _ u v

theorem Same.commitPair (u : i < w) (v : j < w)
    (h : Same r (column (pivot m r w a b x y) i) (column (pivot m r w a b x y) j)) :
    Same r (column (commit m r w a b x y now) i) (column (commit m r w a b x y now) j) := by
  obtain ⟨z,n,q⟩ := h
  refine ⟨z,n,fun t b => ?_⟩
  rw [column,column,at_commit b u,at_commit b v]
  exact q _ b

theorem clear_row (u : i < r) (v : j < w) (ha : a < r) (hb : b < r)
    (e : atEntry m i j = 0) (f : atEntry m i x = 0) (g : atEntry m i y = 0) :
    atEntry (commit m r w a b x y now) i j = 0 := by
  rw [at_commit u v,at_pivot m u v ha hb]
  simp [e,f,g]

variable [DecidableEq F] (l : Lex m r a b x y)
include l

theorem Lex.commit_later (e : j < w) : lead r (column m j) ≤
    lead r (column (commit m r w a b x y now) j) := by
  refine (le_lead _ _ _).mpr ⟨lead_bound r _,fun i hi => ?_⟩
  rw [column,at_commit (hi.trans_le (lead_bound _ _)) e]
  exact before (f := column (pivot m r w a b x y) j) (hi.trans_le (l.later e))

theorem Lex.zero (e : j < w) (u : i = a ∨ i = b) :
    atEntry (commit m r w a b x y now) i j = 0 := by
  rcases u with rfl|rfl
  · rw [at_commit l.left e,at_pivot m l.left e l.left l.right]
    simp [div_self l.nonzero]
  · rw [at_commit l.right e,at_pivot m l.right e l.left l.right]
    simp [div_self l.nonzero]

end

end NR53.Buffered
