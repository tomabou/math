import FastLDMI.Blocking.Shorten

/-!
An ordinary pair uses a one-stage ladder. The outputs of a child
occupy successive stages of its own ladder. When the child inherits
the start, the first entrance is also a forced row.
-/

namespace FastLDMI.Blocking

structure Ladder (C U : Type) where
  q : Selector U
  blocks : Finset C
  depth : C → ℕ
  atStep : C → ℕ → U
  sources : Finset U
  inherited : C → Option U

namespace Ladder
open LDMI Layers Finset

variable {C U V K : Type} [Field K] {l : Ladder C U} {c b : C} {k j : ℕ}
    {x y : U} {P T S : Finset U} {R : Records U K} {rows : U → Word V K}

def Stage (l : Ladder C U) (c : C) (k : ℕ) := c ∈ l.blocks ∧ k < l.depth c

def Needs (l : Ladder C U) (c : C) (k : ℕ) := k ≠ 0 ∨ l.inherited c ≠ none

def link (l : Ladder C U) (c : C) : ℕ → U → Prop
  | 0,y => l.inherited c = some y
  | k+1,y => y ∈ l.q.Y ∧ l.q.head y = l.atStep c k

variable [DecidableEq U]

structure Wiring (l : Ladder C U) (R : Records U K) (rows : U → Word V K) : Prop
    extends l.q.Map R rows where
  whereX : ∀ ⦃c k⦄, l.Stage c k → l.atStep c k ∈ l.q.X
  allX : ∀ x ∈ l.q.X, ∃ c k, l.Stage c k ∧ l.atStep c k = x
  apartX : ∀ ⦃c k b j⦄, l.Stage c k → l.Stage b j →
    l.atStep c k = l.atStep b j → c = b ∧ k = j
  external : Disjoint l.sources R.E
  tip : ∀ ⦃c⦄, c ∈ l.blocks → ∀ ⦃x⦄, l.inherited c = some x → x ∈ l.sources
  unique : ∀ ⦃c b⦄, c ∈ l.blocks → b ∈ l.blocks → ∀ ⦃x⦄,
    l.inherited c = some x → l.inherited b = some x → c = b
  blind : ∀ ⦃c k⦄, l.Stage c k → l.Needs c k → rows (l.atStep c k) = none
  contacts : ∀ ⦃c k⦄, l.Stage c k → l.Needs c k → ∀ y ∈ l.sources ∪ l.q.base,
    Edge R.A (l.atStep c k) y ↔ l.link c k y

theorem Wiring.base_sep (w : l.Wiring R rows) : Disjoint l.sources l.q.base :=
  w.external.mono_right w.toMap.sub

theorem Wiring.no_source (w : l.Wiring R rows) (m : x ∈ l.q.base) :
    x ∉ l.sources := disjoint_right.mp w.base_sep m

theorem Wiring.no_X (w : l.Wiring R rows) (m : x ∈ l.sources) :
    x ∉ l.q.X := fun h => disjoint_left.mp w.base_sep m (Selector.left h)

theorem Wiring.no_Y (w : l.Wiring R rows) (m : x ∈ l.sources) :
    x ∉ l.q.Y := fun h => disjoint_left.mp w.base_sep m (Selector.right h)

omit [DecidableEq U] in
theorem Stage.early (s : l.Stage c k) (le : j ≤ k) : l.Stage c j :=
  ⟨s.1,lt_of_le_of_lt le s.2⟩

omit [DecidableEq U] in
theorem needs_succ (l : Ladder C U) (c : C) (k : ℕ) : l.Needs c (k+1) := .inl (by omega)

theorem Wiring.link_vertex (w : l.Wiring R rows) (s : l.Stage c k) (u : l.link c k y) :
    y ∈ l.sources ∨ y ∈ l.q.Y := by
  cases k with
  | zero => exact .inl (w.tip s.1 u)
  | succ k => exact .inr u.1

theorem Wiring.link_unique (w : l.Wiring R rows) (s : l.Stage c k) (t : l.Stage b j)
    (u : l.link c k y) (v : l.link b j y) : c = b ∧ k = j := by
  cases k with
  | zero =>
    cases j with
    | zero => exact ⟨w.unique s.1 t.1 u v,rfl⟩
    | succ j => exact False.elim (w.no_Y (w.tip s.1 u) v.1)
  | succ k =>
    cases j with
    | zero => exact False.elim (w.no_Y (w.tip t.1 v) u.1)
    | succ j =>
      have d := w.apartX (s.early (Nat.le_succ _)) (t.early (Nat.le_succ _))
        (u.2.symm.trans v.2)
      exact ⟨d.1,congrArg Nat.succ d.2⟩

structure Closed (l : Ladder C U) (P : Finset U) : Prop where
  selected : l.q.Selected P
  step : ∀ ⦃c k⦄, l.Stage c (k+1) → l.atStep c (k+1) ∈ P → l.atStep c k ∈ P

theorem Closed.prior (d : l.Closed P) (s : l.Stage c k) (h : l.atStep c k ∈ P)
    (le : j ≤ k) : l.atStep c j ∈ P := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (s.early (Nat.le_succ _)) (d.step s h)

def span (l : Ladder C U) (P : Finset U) (c : C) :=
  ((range (l.depth c)).filter fun k => l.atStep c k ∈ P).card

theorem span_le (l : Ladder C U) (P : Finset U) (c : C) : l.span P c ≤ l.depth c :=
  (card_filter_le ..).trans_eq (card_range _)

theorem span_mono (l : Ladder C U) {P Q : Finset U} (p : P ⊆ Q) (c : C) :
    l.span P c ≤ l.span Q c :=
  card_le_card fun _ hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,p (mem_filter.mp hk).2⟩

theorem Closed.atStep (d : l.Closed P) (s : l.Stage c k) :
    l.atStep c k ∈ P ↔ k < l.span P c := by
  constructor
  · intro h
    rw [← Nat.succ_le_iff,← card_range k.succ]
    exact card_le_card fun _ hj =>
      mem_filter.mpr ⟨mem_range.mpr ((s.early (Nat.lt_succ_iff.mp (mem_range.mp hj))).2),
        d.prior s h (Nat.lt_succ_iff.mp (mem_range.mp hj))⟩
  contrapose!
  intro h
  rw [← card_range k]
  apply card_le_card
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  rw [mem_range] at a ⊢
  exact lt_of_not_ge (fun e => h (d.prior ⟨s.1,a⟩ b e))

theorem Closed.prepared (d : l.Closed P) (u : c ∈ l.blocks) (e : k < l.span P c) :
    l.Stage c k ∧ l.atStep c k ∈ P := by
  have s : l.Stage c k := ⟨u,e.trans_le (span_le ..)⟩
  exact ⟨s,(d.atStep s).mpr e⟩

end Ladder
end FastLDMI.Blocking
