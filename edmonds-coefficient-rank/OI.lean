import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.OfFn

/-!
# Termination of the two ordered-injection searches

The leading monomial in a star with a distinguished vertex is encoded by diagonal exponents
and a word of exponent vectors for both directions to each remaining vertex.
A pivot coordinate has a fixed number of tensor slots, each constant or
addressing an entry with two vertex and two local indices. We prove that
both classes are well-quasi-ordered under the exact increasing maps used
in the two searches. We also give a generic finite branching search bound.

This file concerns the combinatorics of the searches. It does not assume
or establish any polynomial identities for the resolvent.
-/

set_option autoImplicit false
namespace OI

universe u v

section Words
variable {α : Type u} {β : Type v} {r : α → β → Prop}

/-- Extend an increasing map by matching the new first letters. -/
private def startMap {m n : ℕ} (f : Fin m → Fin n) :
    Fin (m+1) → Fin (n+1) := Fin.cases 0 (fun i => (f i).succ)

private theorem startMap_strict {m n : ℕ} {f : Fin m → Fin n} (h : StrictMono f) :
    StrictMono (startMap f) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => simp [startMap]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j =>
      simpa [startMap] using h (Fin.succ_lt_succ_iff.mp hij)

private theorem get_cons_next (a : α) (l : List α) (i : Fin l.length) :
    (a :: l).get i.succ = l.get i := by
  cases i
  exact List.get_cons_succ

/-- Higman's list comparison produces an actual increasing map of indices. -/
theorem indexing {l : List α} {k : List β} (h : List.SublistForall₂ r l k) :
    ∃ f : Fin l.length → Fin k.length, StrictMono f ∧
      ∀ i, r (l.get i) (k.get (f i)) := by
  induction h with
  | nil =>
    exact ⟨Fin.elim0, fun {i _} _ => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | @cons a b l k hab _ ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨startMap f, startMap_strict hf, ?_⟩
    intro i
    change Fin (l.length + 1) at i
    cases i using Fin.cases with
    | zero => exact hab
    | succ i =>
      change r ((a :: l).get i.succ) ((b :: k).get (f i).succ)
      rw [get_cons_next, get_cons_next]
      exact he i
  | @cons_right b l k _ ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨fun i => (f i).succ, Fin.strictMono_succ.comp hf, ?_⟩
    intro i
    rw [get_cons_next]
    exact he i

theorem ofFn_indexing {m n : ℕ} {a : Fin m → α} {b : Fin n → β}
    (h : List.SublistForall₂ r (List.ofFn a) (List.ofFn b)) :
    ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i, r (a i) (b (f i)) := by
  obtain ⟨f, hf, he⟩ := indexing h
  let ea : (List.ofFn a).length = m := List.length_ofFn
  let eb : (List.ofFn b).length = n := List.length_ofFn
  refine ⟨fun i => Fin.cast eb (f (Fin.cast ea.symm i)), ?_, ?_⟩
  · intro i j hij
    exact (Fin.cast_lt_cast eb).mpr (hf ((Fin.cast_lt_cast ea.symm).mpr hij))
  · intro i
    simpa only [List.get_ofFn, Fin.cast_cast, Fin.cast_refl] using
      he (Fin.cast ea.symm i)

/-- Higman's lemma in the unbundled relation form. -/
theorem higman {s : α → α → Prop} [IsPreorder α s] (h : WellQuasiOrdered s) :
    WellQuasiOrdered (List.SublistForall₂ s) := by
  have ht := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ s
    (Set.partiallyWellOrderedOn_univ_iff.mpr h)
  apply Set.partiallyWellOrderedOn_univ_iff.mp
  simpa using ht

end Words

section Stars

/-- A star monomial. There are n ordinary vertices and one distinguished vertex. -/
structure Star (d : ℕ) where
  n : ℕ
  diagonal : Fin d × Fin d → ℕ
  incident : Fin n → Bool × Fin d × Fin d → ℕ

variable {d : ℕ}

/-- The distinguished vertex stays fixed. All other vertices, including
those with zero exponents, are mapped increasingly among the remaining vertices. -/
def Star.Divides (p q : Star d) : Prop :=
  p.diagonal ≤ q.diagonal ∧
    ∃ f : Fin p.n → Fin q.n, StrictMono f ∧ ∀ i, p.incident i ≤ q.incident (f i)

instance : DecidableRel (@Star.Divides d) := by
  intro p q
  change Decidable ((∀ a, p.diagonal a ≤ q.diagonal a) ∧
    ∃ f : Fin p.n → Fin q.n, StrictMono f ∧ ∀ i a, p.incident i a ≤ q.incident (f i) a)
  infer_instance

theorem star_wqo (d : ℕ) : WellQuasiOrdered (@Star.Divides d) := by
  have hd : WellQuasiOrdered (fun a b : Fin d × Fin d → ℕ => a ≤ b) :=
    wellQuasiOrdered_le
  have hi : WellQuasiOrdered (fun a b : Bool × Fin d × Fin d → ℕ => a ≤ b) :=
    wellQuasiOrdered_le
  intro z
  obtain ⟨i, j, hij, h₁, h₂⟩ := hd.prod (higman hi)
    (fun k => ((z k).diagonal, List.ofFn (z k).incident))
  exact ⟨i, j, hij, h₁, ofFn_indexing h₂⟩

end Stars

section Pivots

/-- One slot of a tensor indexing the coordinates of (1,R) to the h-th power.
A constant slot is none, all other slots give two vertex and two local indices. -/
abbrev Slot (d n : ℕ) := Option ((Fin n × Fin d) × (Fin n × Fin d))

abbrev Slots (d h n : ℕ) := Fin h → Slot d n

structure Pivot (d h : ℕ) where
  n : ℕ
  coord : Slots d h n
  deriving DecidableEq

variable {d h m n : ℕ}

/-- Rename the vertices in a slot without changing its two local indices. -/
def move (f : Fin m → Fin n) : Slot d m → Slot d n
  | none => none
  | some ((i,a),(j,b)) => some ((f i,a),(f j,b))

def Pivot.Embeds (p q : Pivot d h) : Prop :=
  ∃ f : Fin p.n → Fin q.n, StrictMono f ∧ ∀ t, move f (p.coord t) = q.coord t

instance : DecidableRel (@Pivot.Embeds d h) := by
  intro p q
  unfold Pivot.Embeds
  infer_instance

/-- The head stores which slots are constants. For every vertex we store
the two local indices and the incidence of that vertex at either end.
This finite alphabet encoding implements the ordered gap comparison. -/
abbrev Letter (d h : ℕ) := Fin h → Option ((Fin d × Fin d) × Bool × Bool)

def letter (i : Fin n) : Slot d n → Option ((Fin d × Fin d) × Bool × Bool)
  | none => none
  | some ((j,a),(k,b)) => some ((a,b),decide (j=i),decide (k=i))

def Pivot.word (p : Pivot d h) (i : Fin p.n) : Letter d h :=
  fun t => letter i (p.coord t)

def Pivot.constantMask (p : Pivot d h) (t : Fin h) : Bool :=
  (p.coord t).isNone

private theorem recover_slot {p : Slot d m} {q : Slot d n}
    (f : Fin m → Fin n) (null : p.isNone = q.isNone)
    (e : ∀ i, letter i p = letter (f i) q) : move f p = q := by
  rcases p with _ | ⟨⟨i,a⟩,⟨j,b⟩⟩
  · cases q <;> simp_all [move]
  rcases q with _ | ⟨⟨i',a'⟩,⟨j',b'⟩⟩
  · contradiction
  have e₁ := e i
  have e₂ := e j
  simp [letter] at e₁ e₂
  simp [move, e₁.1.1, e₁.1.2, e₁.2.1, e₂.2.2]

theorem pivot_wqo (d h : ℕ) : WellQuasiOrdered (@Pivot.Embeds d h) := by
  have h₀ : WellQuasiOrdered (@Eq (Fin h → Bool)) := Finite.wellQuasiOrdered Eq
  have h₁ : WellQuasiOrdered (@Eq (Letter d h)) := Finite.wellQuasiOrdered Eq
  intro z
  obtain ⟨i,j,hij,e₀,e₁⟩ := h₀.prod (higman h₁)
    (fun k => ((z k).constantMask, List.ofFn (z k).word))
  obtain ⟨f,hf,he⟩ := ofFn_indexing e₁
  refine ⟨i,j,hij,f,hf,fun t => recover_slot f ?_ ?_⟩
  · exact congrFun e₀ t
  · exact fun a => congrFun (he a) t

end Pivots

section Trees

variable {α : Type u} {r : α → α → Prop}

/-- Histories are most recent first. A new record is allowed only when it
does not dominate any earlier record. -/
def Fresh (r : α → α → Prop) (past : List α) (p : α) : Prop :=
  ∀ q ∈ past, ¬ r q p

def Restart (r : α → α → Prop) (next past : List α) : Prop :=
  ∃ p, next = p :: past ∧ Fresh r past p

instance [DecidableRel r] (past : List α) (p : α) : Decidable (Fresh r past p) := by
  unfold Fresh
  infer_instance

/-- Any infinite branch would record an infinite bad sequence. -/
theorem restart_wf (hr : WellQuasiOrdered r) : WellFounded (Restart r) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨g,hg⟩
  unfold Restart at hg
  choose p eq hp using hg
  obtain ⟨i,j,hij,hij'⟩ := hr p
  have mem : p i ∈ g j := by
    clear hij'
    induction j, hij using Nat.le_induction with
    | base => rw [eq]; exact List.mem_cons_self
    | succ j _ ih => rw [eq]; exact List.mem_cons_of_mem _ ih
  exact hp j (p i) mem hij'

variable [DecidableRel r]

/-- One plus the longest possible number of further restarts, for an
arbitrary finite menu depending on the preceding choices. -/
def bound (hr : WellQuasiOrdered r) (menu : List α → Finset α) (past : List α) : ℕ :=
  (restart_wf hr).fix (C := fun _ => ℕ) (fun l rec =>
    1 + (menu l).sup (fun a =>
      if ok : Fresh r l a then rec (a :: l) ⟨a,rfl,ok⟩ else 0)) past

theorem bound_eq (hr : WellQuasiOrdered r) (menu : List α → Finset α) (past : List α) :
    bound hr menu past = 1 + (menu past).sup (fun a =>
      if Fresh r past a then bound hr menu (a :: past) else 0) := by
  unfold bound
  rw [WellFounded.fix_eq]
  simp

theorem bound_pos (hr : WellQuasiOrdered r) (menu : List α → Finset α) (past : List α) :
    0 < bound hr menu past := by
  rw [bound_eq]
  exact Nat.add_pos_left (by decide) _

theorem bound_descends (hr : WellQuasiOrdered r) (menu : List α → Finset α)
    {past : List α} {a : α} (ha : a ∈ menu past) (ok : Fresh r past a) :
    bound hr menu (a :: past) < bound hr menu past := by
  rw [bound_eq hr menu past]
  have h := Finset.le_sup (f := fun p =>
    if Fresh r past p then bound hr menu (p :: past) else 0) ha
  simp only [if_pos ok] at h
  exact lt_of_le_of_lt h (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)

end Trees

section Sequences

variable {α : Type u} {r : α → α → Prop}

/-- The first n records in the order expected by Fresh. -/
def previous (z : ℕ → α) (n : ℕ) := ((List.range n).reverse.map z)

@[simp] theorem previous_len (z : ℕ → α) (n : ℕ) :
    (previous z n).length = n := by simp [previous]

@[simp] theorem previous_zero (z : ℕ → α) : previous z 0 = [] := rfl

theorem previous_succ (z : ℕ → α) (n : ℕ) :
    previous z (n+1) = z n :: previous z n := by
  simp [previous, List.range_succ]

theorem previous_mem (z : ℕ → α) {n : ℕ} {a : α} :
    a ∈ previous z n ↔ ∃ i, i < n ∧ z i = a := by
  simp [previous]

variable [DecidableRel r]

/-- The recursive bound is a cutoff. It is enough that the input sequence
respects its menus before the cutoff. -/
theorem before_cutoff (hr : WellQuasiOrdered r) (menu : List α → Finset α)
    (z : ℕ → α) (hm : ∀ i < bound hr menu [], z i ∈ menu (previous z i)) :
    ∃ i j, i < j ∧ j < bound hr menu [] ∧ r (z i) (z j) := by
  by_contra bad
  have fresh (j : ℕ) (hj : j < bound hr menu []) : Fresh r (previous z j) (z j) := by
    intro a ha
    obtain ⟨i,hij,rfl⟩ := (previous_mem z).mp ha
    exact fun e => bad ⟨i,j,hij,hj,e⟩
  have dec (j : ℕ) (hj : j ≤ bound hr menu []) :
      bound hr menu (previous z j) + j ≤ bound hr menu [] := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [previous_succ]
      have back := ih (Nat.le_of_succ_le hj)
      have step := bound_descends hr menu (hm j hj) (fresh j hj)
      omega
  have low := dec _ le_rfl
  have pos := bound_pos hr menu (previous z (bound hr menu []))
  omega

end Sequences

section PivotSearch

variable {d h : ℕ}

private def pivotLevel (d h n : ℕ) : Finset (Pivot d h) :=
  Finset.univ.image (fun a : Slots d h n => ⟨n,a⟩)

/-- The candidate pivot at step t comes from an array on t+1 vertices. -/
def pivotMenu (d h : ℕ) (past : List (Pivot d h)) : Finset (Pivot d h) :=
  pivotLevel d h (past.length+1)

def pivotBound (d h : ℕ) : ℕ := bound (pivot_wqo d h) (pivotMenu d h) []

theorem pivotBound_pos (d h : ℕ) : 0 < pivotBound d h :=
  bound_pos (pivot_wqo d h) (pivotMenu d h) []

theorem pivots_comparable (p : ∀ n : ℕ, Slots d h (n+1)) :
    ∃ i j, i < j ∧ j < pivotBound d h ∧
      ∃ f : Fin (i+1) → Fin (j+1), StrictMono f ∧
        ∀ t, move f (p i t) = p j t := by
  let z : ℕ → Pivot d h := fun i => ⟨i+1,p i⟩
  have hm (i : ℕ) : z i ∈ pivotMenu d h (previous z i) := by
    unfold pivotMenu
    rw [previous_len]
    unfold pivotLevel
    exact Finset.mem_image.mpr ⟨p i, Finset.mem_univ _, rfl⟩
  exact before_cutoff (pivot_wqo d h) (pivotMenu d h) z (fun i _ => hm i)

/-- If a full-space leading position remains a leading position in the
proper-support space of every larger array after increasing injections,
then one level up to the cutoff has no new pivot. -/
theorem pivot_stabilizes
    (full proper : ∀ n : ℕ, Slots d h n → Prop)
    (transfer : ∀ i j : ℕ, 0 < i → i < j → j ≤ pivotBound d h →
      ∀ (p : Slots d h i), full i p →
      ∀ (f : Fin i → Fin j), StrictMono f →
      proper j (fun t => move f (p t))) :
    ∃ n, 0 < n ∧ n ≤ pivotBound d h ∧ ∀ p, full n p → proper n p := by
  by_contra bad
  push_neg at bad
  have choices (i : ℕ) : ∃ p : Slots d h (i+1),
      i < pivotBound d h → full (i+1) p ∧ ¬proper (i+1) p := by
    by_cases hi : i < pivotBound d h
    · obtain ⟨p,hp,hq⟩ := bad (i+1) (Nat.succ_pos _) hi
      exact ⟨p, fun _ => ⟨hp,hq⟩⟩
    · exact ⟨fun _ => none, fun u => (hi u).elim⟩
  choose p hp using choices
  obtain ⟨i,j,hij,hj,f,hf,he⟩ := pivots_comparable p
  have ok := transfer (i+1) (j+1) (Nat.succ_pos _) (Nat.succ_lt_succ hij) hj
    (p i) (hp i (hij.trans hj)).1 f hf
  rw [funext he] at ok
  exact (hp j hj).2 ok

end PivotSearch

section RuleSearch

variable {d : ℕ} {Rule : Type u}

/-- A rule may carry arbitrary data in addition to its leading monomial. -/
def Dominated (lead : Rule → Star d) (x y : Rule) : Prop :=
  Star.Divides (lead x) (lead y)

instance (lead : Rule → Star d) : DecidableRel (Dominated lead) :=
  fun _ _ => inferInstanceAs (Decidable (Star.Divides _ _))

theorem rule_wqo (lead : Rule → Star d) : WellQuasiOrdered (Dominated lead) :=
  fun z => star_wqo d (lead ∘ z)

/-- No infinite path of restarts adding leading star monomials escaping
every previous rule, irrespective of any auxiliary data in those rules. -/
theorem rule_restart_wf (lead : Rule → Star d) :
    WellFounded (Restart (Dominated lead)) := restart_wf (rule_wqo lead)

end RuleSearch

end OI
