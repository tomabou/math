import GMP.Time.Search.Ledger
import GMP.Time.Search.Priority

/-!
# Two orders inside a day

The reservation partition processes all old high positions before the
high positions first introduced during Join. The scan partition follows
the actual scan priority. Both serial clocks here number events for
analysis only. They need not advance through absent pairs.
-/

namespace GMP.Search.LocalGraph

open Position

variable {T : MergeTree} (G : LocalGraph T)

/-- The public priority of local copies, including their global levels. -/
structure Keys where
  pos : ℕ → Position
  high : ∀ ⦃x y⦄, G.edge x y → level (pos y) < level (pos x)
  hi : ∀ ⦃x y a b⦄, G.edge x y → G.edge a b → G.highKey x < G.highKey a → pos x < pos a
  lo : ∀ ⦃x y a b⦄, G.edge x y → G.edge a b → G.lowKey y < G.lowKey b → pos y < pos b

namespace Keys

variable {G} (K : G.Keys)

def rank (x y : ℕ) := priority (K.pos x) (K.pos y)
def day (x y : ℕ) := level (K.pos x) + level (K.pos y)

variable {x y a b : ℕ}

theorem oriented_eq (e : G.edge x y) : K.rank x y = oriented (K.pos x) (K.pos y) :=
  priority_of_le (Position.le_iff.mpr (.inl (K.high e)))

theorem day_le (e : G.edge x y) (f : G.edge a b) (lt : K.rank x y < K.rank a b) :
    K.day x y ≤ K.day a b := by
  rw [K.oriented_eq e,K.oriented_eq f] at lt
  exact Prod.Lex.monotone_fst _ _ (Prod.Lex.monotone_fst _ _ lt.le)

theorem day_lt (e : G.edge x y) (f : G.edge a b) (lt : K.day x y < K.day a b) :
    K.rank x y < K.rank a b := by
  rw [K.oriented_eq e,K.oriented_eq f]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Prod.Lex.toLex_lt_toLex.mpr (.inl lt)))

theorem unique (e : G.edge x y) (f : G.edge a b) (h : K.rank x y = K.rank a b) :
    x = a ∧ y = b := by
  rw [K.oriented_eq e,K.oriented_eq f] at h
  have high : K.pos x = K.pos a := congrArg (fun p : Priority => (ofLex (ofLex p).1).2) h
  have low : K.pos y = K.pos b := congrArg (fun p : Priority => (ofLex p).2) h
  constructor
  · apply G.highInj
    exact le_antisymm (le_of_not_gt (fun h => high.not_gt (K.hi f e h)))
      (le_of_not_gt (fun h => high.not_lt (K.hi e f h)))
  apply G.lowInj
  exact le_antisymm (le_of_not_gt (fun h => low.not_gt (K.lo f e h)))
    (le_of_not_gt (fun h => low.not_lt (K.lo e f h)))

/-- Compare days first. Within a day old positions precede new ones
and the original priority is used inside either group. -/
def Before (old : ℕ → ℕ → Prop) (x y a b : ℕ) : Prop :=
  K.day x y < K.day a b ∨
    K.day x y = K.day a b ∧ ((old x y ∧ ¬old a b) ∨
      ((old x y ↔ old a b) ∧ K.rank x y < K.rank a b))

end Keys

/-- The two clocks number the same edges. A newly created high vertex
is unavailable throughout the advance work on the old graph. -/
structure Calendar extends G.Keys where
  old : ℕ → ℕ → Prop
  work : ℕ → ℕ → ℕ
  scan : ℕ → ℕ → ℕ
  work_lt : ∀ ⦃x y a b⦄, G.edge x y → G.edge a b →
    (work x y < work a b ↔ toKeys.Before old x y a b)
  scan_lt : ∀ ⦃x y a b⦄, G.edge x y → G.edge a b →
    (scan x y < scan a b ↔ toKeys.rank x y < toKeys.rank a b)
  present : ∀ ⦃x y⦄, G.edge x y → G.birth x ≤ work x y ∧ G.birth y ≤ work x y
  deferred : ∀ ⦃x y a b⦄, G.edge x y → G.edge a b → old x y → ¬old a b →
    toKeys.day x y = toKeys.day a b → work x y < G.birth a

namespace Calendar

variable {G} (C : G.Calendar) {x y a b : ℕ}

theorem before_old (e : G.edge x y) (f : G.edge a b) (old : C.old x y)
    (prior : C.work a b < C.work x y) : C.rank a b < C.rank x y := by
  rcases (C.work_lt f e).mp prior with days | ⟨_,⟨_,no⟩ | ⟨_,lt⟩⟩
  · exact C.day_lt f e days
  · exact (no old).elim
  exact lt

theorem before_new (e : G.edge x y) (f : G.edge a b) (late : ¬C.old x y)
    (prior : C.rank a b < C.rank x y) : C.work a b < C.work x y := by
  apply (C.work_lt f e).mpr
  rcases (C.day_le f e prior).lt_or_eq with lt | same
  · exact .inl lt
  refine .inr ⟨same,?_⟩
  by_cases old : C.old a b
  · exact .inl ⟨old,late⟩
  exact .inr ⟨iff_of_false old late,prior⟩

theorem before_available (e : G.edge x y) (f : G.edge a b) (old : C.old x y)
    (born : G.birth a ≤ C.work x y) (prior : C.rank a b < C.rank x y) :
    C.work a b < C.work x y := by
  apply (C.work_lt f e).mpr
  rcases (C.day_le f e prior).lt_or_eq with lt | same
  · exact .inl lt
  have old' : C.old a b := by
    by_contra h
    exact born.not_gt (C.deferred e f old h same.symm)
  exact .inr ⟨same,.inr ⟨iff_of_true old' old,prior⟩⟩

theorem scan_unique (e : G.edge x y) (f : G.edge a b) (h : C.scan x y = C.scan a b) :
    x = a ∧ y = b :=
  C.unique e f (le_antisymm (le_of_not_gt fun h' => h.not_gt ((C.scan_lt f e).mpr h'))
    (le_of_not_gt fun h' => h.not_lt ((C.scan_lt e f).mpr h')))

theorem work_unique (e : G.edge x y) (f : G.edge a b) (h : C.work x y = C.work a b) :
    x = a ∧ y = b := by
  have prior : ∀ ⦃i j p q⦄, G.edge i j → G.edge p q →
      C.work i j = C.work p q → ¬C.rank i j < C.rank p q := by
    intro i j p q s t time lt
    apply time.not_lt
    by_cases old : C.old p q
    · exact C.before_available t s old ((C.present s).1.trans time.le) lt
    exact C.before_new t s old lt
  exact C.unique e f (le_antisymm (le_of_not_gt (prior f e h.symm))
    (le_of_not_gt (prior e f h)))

end Calendar
end GMP.Search.LocalGraph
