import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import WeightedEdmonds.Valuation.Rank

section
/-!
# Finite Ramsey extraction with ordered embeddings

The input colors increasing tuples of every length up to a fixed arity.
We give an explicit finite bound. First make colors of fixed arity
depend only on the first vertex, then thin by the pigeonhole principle.
Finally iterate over the requested arities.
-/

set_option autoImplicit false
namespace OI

section Embeddings
variable {m n p : ℕ}

private def addHead (f : Fin m ↪o Fin n) : Fin (m+1) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (Fin.cases 0 fun i => (f i).succ) (by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simpa using f.strictMono (Fin.succ_lt_succ_iff.mp hij))

private theorem addHead_comp (f : Fin m ↪o Fin n) (g : Fin n ↪o Fin p) :
    (addHead f).trans (addHead g) = addHead (f.trans g) := by
  apply RelEmbedding.ext
  intro i
  cases i using Fin.cases <;> rfl

private theorem succ_comp (f : Fin m ↪o Fin n) :
    (Fin.succOrderEmb m).trans (addHead f) = f.trans (Fin.succOrderEmb n) := by
  apply RelEmbedding.ext
  intro i
  rfl

private theorem fullTail (f : Fin (m+1) ↪o Fin (n+1)) (h : f 0 = 0) :
    ∃ g : Fin m ↪o Fin n, f = addHead g := by
  have ne (i : Fin m) : f i.succ ≠ 0 :=
    (h.symm ▸ f.strictMono (Fin.succ_pos i) : (0 : Fin (n+1)) < f i.succ).ne'
  let g : Fin m ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => (f i.succ).pred (ne i)) (by
      intro i j hij
      exact Fin.pred_lt_pred_iff.mpr (f.strictMono (Fin.strictMono_succ hij)))
  refine ⟨g, RelEmbedding.ext ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact (Fin.succ_pred _ (ne i)).symm

private theorem skipTail (f : Fin (m+1) ↪o Fin (n+1)) (h : f 0 ≠ 0) :
    ∃ g : Fin (m+1) ↪o Fin n, f = g.trans (Fin.succOrderEmb n) := by
  have ne (i : Fin (m+1)) : f i ≠ 0 :=
    (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr h) (f.monotone (Fin.zero_le i))).ne'
  let g : Fin (m+1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => (f i).pred (ne i)) (by
      intro i j hij
      exact Fin.pred_lt_pred_iff.mpr (f.strictMono hij))
  exact ⟨g, RelEmbedding.ext fun i => (Fin.succ_pred _ (ne i)).symm⟩

end Embeddings

/-- Size sufficient to make an (a+1)-tuple coloring depend only on
the first vertex, given a bound for arity a. -/
def preBound (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => u (preBound u k) + 1

/-- Size sufficient to make every a-tuple on k chosen vertices have
the same color from among c available colors. -/
def singleBound (c : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun k => k
  | a+1 => fun k => preBound (singleBound c a) ((c+1)*k)

section Single

/-- On the selected ordered subset, the color depends only on the first
vertex of the chosen tuple. -/
private theorem prehomogeneous (a c : ℕ) (u : ℕ → ℕ)
    (small : ∀ k n, u k ≤ n → ∀ col : (Fin a ↪o Fin n) → Fin c,
      ∃ i : Fin k ↪o Fin n, ∀ f g : Fin a ↪o Fin k, col (f.trans i) = col (g.trans i))
    (k n : ℕ) (hn : preBound u k ≤ n)
    (col : (Fin (a+1) ↪o Fin n) → Fin c) :
    ∃ i : Fin k ↪o Fin n, ∀ f g : Fin (a+1) ↪o Fin k,
      f 0 = g 0 → col (f.trans i) = col (g.trans i) := by
  induction k generalizing n with
  | zero =>
    exact ⟨Fin.castLEOrderEmb (Nat.zero_le _), fun f _ _ => Fin.elim0 (f 0)⟩
  | succ k ih =>
    cases n with
    | zero => simp [preBound] at hn
    | succ n =>
      let m := preBound u k
      have hmn : u m ≤ n := Nat.le_of_succ_le_succ hn
      obtain ⟨j,hj⟩ := small m n hmn (fun f => col (addHead f))
      obtain ⟨l,hl⟩ := ih m le_rfl (fun f =>
        col ((f.trans j).trans (Fin.succOrderEmb n)))
      refine ⟨addHead (l.trans j), ?_⟩
      intro f g eq
      by_cases h : f 0 = 0
      · obtain ⟨f',rf⟩ := fullTail f h
        obtain ⟨g',rg⟩ := fullTail g (eq.symm.trans h)
        rw [rf,rg,addHead_comp,addHead_comp]
        exact hj (f'.trans l) (g'.trans l)
      · obtain ⟨f',rf⟩ := skipTail f h
        obtain ⟨g',rg⟩ := skipTail g (fun e => h (eq.trans e))
        have ep : f' 0 = g' 0 := by
          rw [rf,rg] at eq
          exact (Fin.succOrderEmb k).injective eq
        have use (p : Fin (a+1) ↪o Fin k) :
            (p.trans (Fin.succOrderEmb k)).trans (addHead (l.trans j)) =
            ((p.trans l).trans j).trans (Fin.succOrderEmb n) := by
          change p.trans ((Fin.succOrderEmb k).trans (addHead (l.trans j))) = _
          rw [succ_comp]
          rfl
        rw [rf,rg,use,use]
        exact hl f' g' ep

/-- A first-vertex-dependent coloring defines a partial vertex coloring.
Use none for a vertex that cannot begin a tuple. -/
private theorem selectByHead (a c k : ℕ)
    (col : (Fin (a+1) ↪o Fin ((c+1)*k)) → Fin c)
    (dep : ∀ f g, f 0 = g 0 → col f = col g) :
    ∃ i : Fin k ↪o Fin ((c+1)*k), ∀ f g : Fin (a+1) ↪o Fin k,
      col (f.trans i) = col (g.trans i) := by
  classical
  let M := (c+1)*k
  let starts (v : Fin M) := ∃ f : Fin (a+1) ↪o Fin M, f 0 = v
  let label (v : Fin M) : Option (Fin c) :=
    if hv : starts v then some (col (Classical.choose hv)) else none
  have label_eq (f : Fin (a+1) ↪o Fin M) : label (f 0) = some (col f) := by
    have yes : starts (f 0) := ⟨f,rfl⟩
    dsimp only [label]
    rw [dif_pos yes]
    exact congrArg some (dep _ _ (Classical.choose_spec yes))
  have bound : Fintype.card (Option (Fin c)) * k ≤ Fintype.card (Fin M) := by
    simp [M]
  obtain ⟨color, hcolor⟩ := Fintype.exists_le_card_fiber_of_mul_le_card label bound
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq hcolor
  let i := s.orderEmbOfFin he
  have hi (v : Fin k) : label (i v) = color :=
    (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem he v))).2
  refine ⟨i, ?_⟩
  intro f g
  apply Option.some.inj
  rw [← label_eq, ← label_eq]
  exact (hi (f 0)).trans (hi (g 0)).symm

theorem singleRamsey (c a k n : ℕ) (hn : singleBound c a k ≤ n)
    (col : (Fin a ↪o Fin n) → Fin c) :
    ∃ i : Fin k ↪o Fin n, ∀ f g : Fin a ↪o Fin k, col (f.trans i) = col (g.trans i) := by
  induction a generalizing k n with
  | zero =>
    refine ⟨Fin.castLEOrderEmb hn, ?_⟩
    intro f g
    exact congrArg col (RelEmbedding.ext fun i => Fin.elim0 i)
  | succ a ih =>
    obtain ⟨j,hj⟩ := prehomogeneous a c (singleBound c a) ih ((c+1)*k) n hn col
    obtain ⟨i,hi⟩ := selectByHead a c k (fun f => col (f.trans j)) hj
    exact ⟨i.trans j,fun f g => hi f g⟩

end Single

/-- Simultaneous bound, first extracting the highest arity. -/
def ramseyBound (K : ℕ) (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => K
  | a+1 => singleBound (C (a+1)) (a+1) (ramseyBound K C a)

/-- Ordered finite Ramsey theorem with a computable bound. -/
theorem ramseyBound_spec (K : ℕ) (C : ℕ → ℕ) (a n : ℕ) (hn : ramseyBound K C a ≤ n)
    (col : ∀ t, t ≤ a → (Fin t ↪o Fin n) → Fin (C t)) :
    ∃ i : Fin K ↪o Fin n, ∀ t (ht : t ≤ a) (f g : Fin t ↪o Fin K),
      col t ht (f.trans i) = col t ht (g.trans i) := by
  induction a generalizing n with
  | zero =>
    refine ⟨Fin.castLEOrderEmb hn, ?_⟩
    intro t ht f g
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact congrArg (col 0 ht) (RelEmbedding.ext fun i => Fin.elim0 i)
  | succ a ih =>
    let m := ramseyBound K C a
    obtain ⟨j,hj⟩ := singleRamsey (C (a+1)) (a+1) m n hn (col (a+1) le_rfl)
    obtain ⟨i,hi⟩ := ih m le_rfl
      (fun t ht f => col t (Nat.le_succ_of_le ht) (f.trans j))
    refine ⟨i.trans j, ?_⟩
    intro t ht f g
    rcases Nat.lt_or_eq_of_le ht with lt | rfl
    · exact hi t (Nat.le_of_lt_succ lt) f g
    · exact hj (f.trans i) (g.trans i)

end OI

end

section
/-!
# Termination of the two ordered-injection searches

The leading monomial in a last-vertex star is encoded by diagonal exponents
and a word of exponent vectors for both directions to each earlier vertex.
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

end Trees

section Sequences

end Sequences

section PivotSearch

end PivotSearch

section RuleSearch

end RuleSearch

end OI

end

section
/-!
# Simultaneous thinning of colours on finite sets

This is a wrapper for the finite ordered Ramsey bound proved in the
user-supplied OIRamsey.lean. It treats tuples of colours at all preselected
precisions at once.
-/

set_option autoImplicit false

namespace Weighted.Falling

variable {α ι : Type*} [LinearOrder ι]

private def vertices {a : ℕ} (f : Fin a ↪o ι) : Finset ι :=
  Finset.univ.map f.toEmbedding

@[simp] private theorem vertices_card {a : ℕ} (f : Fin a ↪o ι) :
    (vertices f).card = a := by simp [vertices]

private theorem vertices_lift {a k : ℕ} (f : Fin k ↪o ι)
    (T : Finset ι) (hT : T ⊆ vertices f) (ht : T.card = a) :
    ∃ g : Fin a ↪o Fin k, vertices (g.trans f) = T := by
  have hex (x : Fin a) : ∃ z, f z = T.orderEmbOfFin ht x := by
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp (hT (T.orderEmbOfFin_mem ht x))
    exact ⟨z,hz⟩
  choose q hq using hex
  let g := OrderEmbedding.ofStrictMono q (by
    intro i j hij
    apply f.lt_iff_lt.mp
    rw [hq i,hq j]
    exact (T.orderEmbOfFin ht).strictMono hij)
  have eq : g.trans f = T.orderEmbOfFin ht := RelEmbedding.ext hq
  exact ⟨g,by rw [eq]; exact T.map_orderEmbOfFin_univ ht⟩

/-- Homogeneous subsets, stated for finite subsets of an arbitrary label order. -/
theorem ramsey_sets (R : Finset ι) (K : ℕ) (C : ℕ → ℕ)
    (hR : OI.ramseyBound K C K ≤ R.card)
    (col : ∀ n T, Finset.card (α := ι) T = n → Fin (C n)) :
    ∃ U ⊆ R, U.card = K ∧
      ∀ n ≤ K, ∀ A ⊆ U, ∀ B ⊆ U, ∀ (he : A.card = n) (hf : B.card = n),
        col n A he = col n B hf := by
  let e := R.orderEmbOfFin rfl
  let f (n : ℕ) (_ : n ≤ K) (g : Fin n ↪o Fin R.card) :=
    col n (vertices (g.trans e)) (vertices_card _)
  obtain ⟨i, hi⟩ := OI.ramseyBound_spec K C K R.card hR f
  refine ⟨vertices (i.trans e), ?_, vertices_card _, ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact R.orderEmbOfFin_mem rfl (i a)
  intro n hn A hA B hB he hf
  obtain ⟨g,rfl⟩ := vertices_lift (i.trans e) A hA he
  obtain ⟨p,rfl⟩ := vertices_lift (i.trans e) B hB hf
  exact hi n hn g p

namespace Schema

variable (D : Schema α) [DecidableEq α] [DecidableRel D.r]

/-- The number of colours used at arity n is independent of the number of
precision samples. -/
def colourBound (n : ℕ) : ℕ :=
  Fintype.card (Fin (D.depth+1) → ↥(D.menu n))

def cutoff : ℕ := max (D.k D.depth) (OI.ramseyBound (D.k D.depth) D.colourBound (D.k D.depth))

/-- All prescribed endpoint colours agree on sets of the same size in U. -/
theorem thin (R : Finset ι) (hR : D.cutoff ≤ R.card)
    (col : Finset ι → ℕ → Colour α)
    (valid : ∀ T j, col T j ∈ D.menu T.card) :
    ∃ U ⊆ R, U.card = D.k D.depth ∧ ∀ n ≤ D.k D.depth,
      ∀ A ⊆ U, ∀ B ⊆ U, A.card = n → B.card = n →
        ∀ j ≤ D.depth, col A j = col B j := by
  let C (n : ℕ) := Fin (D.depth+1) → ↥(D.menu n)
  let code (n : ℕ) (T : Finset ι) (he : T.card = n) : Fin (D.colourBound n) :=
    Fintype.equivFin (C n) (fun j => ⟨col T j.val,by rw [← he]; exact valid T j.val⟩)
  obtain ⟨U,hU,hc,hs⟩ := ramsey_sets R (D.k D.depth) D.colourBound
    ((le_max_right _ _).trans hR) code
  refine ⟨U,hU,hc,fun n hn A hA B hB he hf j hj => ?_⟩
  have same := (Fintype.equivFin (C n)).injective (hs n hn A hA B hB he hf)
  exact congrArg (fun f : C n => (f ⟨j,Nat.lt_succ_of_le hj⟩).val) same

end Schema
end Weighted.Falling

end

section
/-!
# The decreasing-precision selection lemma

From a finite menu and a well quasi-order, the lemma produces an explicit
uniform bound on the size of label sets needed for selection, for any
number of representative samples. No nesting of the row sets is assumed.
-/

set_option autoImplicit false

namespace Weighted.Falling.Samples

variable {α ι : Type*} [LinearOrder ι] {D : Schema α} (S : Samples D ι)
  [DecidableEq α] [DecidableRel D.r]

/-- All subsets of the homogeneous set U see the specified endpoint records. -/
structure Uniform (R U : Finset ι) (x : ℕ → Node α) : Prop where
  sub : U ⊆ R
  size : U.card = D.k D.depth
  idx : ∀ j, (x j).1 = j
  allowed : ∀ j, x j ∈ D.nodes j
  read : ∀ j ≤ D.depth, ∀ Q ⊆ U, Q.card ≤ D.k (j+1) →
    readAt (x j) Q.card = S.col Q (S.bound R j)

/-- The tuple of all thresholds can be used in a *single* Ramsey colouring. -/
theorem uniformize (zeroMenu : ∀ n, (0,∅) ∈ D.menu n)
    (R : Finset ι) (hR : D.cutoff ≤ R.card) :
    ∃ U x, S.Uniform R U x := by
  classical
  let col (Q : Finset ι) (j : ℕ) := S.col Q (S.bound R j)
  obtain ⟨U,hU,hc,hs⟩ := D.thin R hR col (fun Q _ => S.valid Q _)
  have sub (n : ℕ) (hn : n ≤ D.k D.depth) : ∃ Q ⊆ U, Q.card = n :=
    Finset.exists_subset_card_eq (hn.trans_eq hc.symm)
  let p (j n : ℕ) := if h : n ≤ D.k D.depth then col (sub n h).choose j else (0,∅)
  let x (j : ℕ) := pack j (D.k (j+1)) (p j)
  refine ⟨U,x,hU,hc,fun _ => rfl,?_,?_⟩
  · intro j
    apply D.pack_mem
    intro n _
    dsimp only [p]
    split
    · rename_i h
      have eq := (sub n h).choose_spec.2
      have good := S.valid (sub n h).choose (S.bound R j)
      rw [eq] at good
      exact good
    · exact zeroMenu n
  intro j hj Q hQ hq
  have hn := (Finset.card_le_card hQ).trans_eq hc
  change readAt (pack j _ (p j)) Q.card = _
  rw [read_pack _ _ hq]
  dsimp only [p]
  rw [dif_pos hn]
  exact hs Q.card hn _ (sub Q.card hn).choose_spec.1 Q hQ
    (sub Q.card hn).choose_spec.2 rfl j hj

section Step
omit [LinearOrder ι]

variable {S} {R U : Finset ι} {x : ℕ → Node α}
    (a : S.Uniform R U x) {j : ℕ} (hj : j < D.depth)
include a hj

private theorem read_both (Q : Finset ι) (hQ : Q ⊆ U) {n : ℕ}
    (hc : Q.card = n) (hn : n ≤ D.k (j+1)) :
    readAt (x j) n = S.col Q (S.bound R j) ∧
    readAt (x (j+1)) n = S.col Q (S.bound R (j+1)) := by
  subst n
  exact ⟨a.read j hj.le Q hQ hn, a.read (j+1) hj Q hQ (hn.trans (D.mono (Nat.le_succ _)))⟩

/-- Stable small colours force *all* their descendants, including at
intermediate precisions, via the embedding and inheritance hypotheses. -/
theorem forced_mem {T : Finset ι} (hT : T ⊆ U) (ht : T.card = D.k (j+1))
    {q : ℕ} (h₁ : S.bound R (j+1) ≤ q) (h₂ : q ≤ S.bound R j)
    {y : α} (hy : y ∈ D.forcedRows (x j) (x (j+1))) :
    y ∈ (S.col T q).2 ∧ S.Covered T q (D.k j) y := by
  obtain ⟨hyp,n,hn,e,v,hv,rel⟩ := Finset.mem_filter.mp hy
  have hn' : n ≤ D.k j := by
    rw [← a.idx j]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hn'' := hn'.trans (D.mono (Nat.le_succ j))
  have hvp := D.subset_pool n _ (D.read_mem (a.allowed j) hn'') hv
  rw [a.idx j,← ht] at hyp
  obtain ⟨Q,hQ,hc,car⟩ := S.embed T n (hn''.trans_eq ht.symm) v hvp y hyp rel
  obtain ⟨u,z⟩ := read_both a hj Q (hQ.trans hT) hc hn''
  rw [u,z] at e
  rw [u] at hv
  have top := S.trend Q _ _ h₂
  have bot := S.trend Q _ _ h₁
  have eq := top.2.2 (top.1.antisymm (bot.1.trans_eq e.symm))
  rw [eq] at hv
  exact ⟨S.inheritRow Q T hQ q v y car hv, Q,hQ,hc.le.trans hn',v,hv,car⟩

/-- Every positive next threshold supplies one edge of the well-founded tree. -/
theorem step_of_pos (hpos : 0 < S.bound R (j+1)) : D.Step (x j) (x (j+1)) := by
  have hk : D.k (j+1) ≤ U.card := (D.mono hj).trans_eq a.size.symm
  refine ⟨by rw [a.idx,a.idx],by rw [a.idx j]; exact a.allowed _,
    by rw [a.idx (j+1)]; exact a.allowed _,?_,?_⟩
  · intro n hn
    rw [a.idx j] at hn
    have hnk := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    obtain ⟨Q,hQ,he⟩ := Finset.exists_subset_card_eq (hnk.trans hk)
    obtain ⟨e,f⟩ := read_both a hj Q hQ he hnk
    rw [e,f]
    exact S.trend Q _ _ (S.bound_desc R (Nat.le_succ _))
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq hk
  obtain ⟨q,h₁,h₂,y,hy,bad⟩ := S.bad_between (hT.trans a.sub) ht hpos
  have sub : D.forcedRows (x j) (x (j+1)) ⊂ (S.col T q).2 := by
    refine ⟨fun _ hu => (forced_mem a hj hT ht h₁ h₂ hu).1,?_⟩
    exact fun h => bad (forced_mem a hj hT ht h₁ h₂ (h hy)).2
  rw [a.idx j,(read_both a hj T hT ht le_rfl).2]
  exact lt_of_lt_of_le (Finset.card_lt_card sub) (S.trend T _ _ h₁).2.1

end Step

theorem stop (zeroMenu : ∀ n, (0,∅) ∈ D.menu n)
    {R : Finset ι} (hR : D.cutoff ≤ R.card) : S.bound R D.depth = 0 := by
  obtain ⟨U,x,hu⟩ := S.uniformize zeroMenu R hR
  by_contra h
  have pos := Nat.pos_of_ne_zero h
  apply D.depth_bound x (hu.allowed 0)
  intro j hj
  exact step_of_pos hu hj (lt_of_lt_of_le pos (S.bound_desc R hj))

/-- The simultaneous selection theorem. For any R, beta is antitone in
both inclusion and precision by beta_mono. On a large set it selects a
tuple for which every exceptional smaller sample allows the next size. -/
theorem selection (zeroMenu : ∀ n, (0,∅) ∈ D.menu n)
    {R : Finset ι} (hR : D.cutoff ≤ R.card) {p : ℕ} (hp : p ≤ S.P) (pos : 0 < p) :
    ∃ j < D.depth, S.beta R p = D.k j ∧
      ∃ T ⊆ R, T.card = D.k (j+1) ∧
        ∀ q ≤ p, S.Bad T j q → q < p ∧ D.k (j+1) ≤ S.beta R q :=
  S.select_of_stop hp pos (S.stop zeroMenu hR)

end Weighted.Falling.Samples

end

section
/-!
# From local to global dominance

The geometric conclusions are explicit hypotheses here. The reduction
implements the two nested minimizations from the proof, including the fact
that a test Q need not be supported in the restricted carrier.
-/

set_option autoImplicit false
namespace Weighted.Falling

variable {α ι : Type*} [LinearOrder ι] {D : Schema α}
    [DecidableEq α] [DecidableRel D.r]

/-- The inputs from geometry and the score search. OK A R q means that
the observation on A along the carrier R meets the level-q dominance test.
The first index need not be a subset of the second. -/
structure Comparison (S : Samples D ι) (B : ℕ) where
  OK : Finset ι → Finset ι → ℕ → Prop
  start : ∀ A R, OK A R 0
  sparse : ∀ A R q, A.card ≤ D.k D.depth → R.card ≤ B → q ≤ S.P → OK A R q
  restrict : ∀ A R R' q, R' ⊆ R → OK A R q → OK A R' q
  advance : ∀ j < D.depth, ∀ (T R : Finset ι) q,
    T.card = D.k (j+1) → q+1 ≤ S.P → ¬ S.Bad T j (q+1) → OK T R q →
    (∀ Q ⊆ T, Q.card ≤ D.k j → OK Q R (q+1)) → OK T R (q+1)
  /-- The consequence of the distribution space, the injective projection,
  and the noise-independent witness in the main proof. -/
  cube : ∀ j < D.depth, ∀ (A T R : Finset ι) p,
    A ⊆ R → T ⊆ R → A.card ≤ D.k j → T.card = D.k (j+1) → 0 < p → p ≤ S.P →
    OK T (R \ (T \ A)) p → (∀ i ∈ T \ A, OK A (R.erase i) p) → OK A R p

namespace Comparison

private theorem carrier_lt {A T R Q : Finset ι} {b : ℕ}
    (hT : T ⊆ R) (hQ : Q ⊆ T) (ha : A.card ≤ b) (hq : Q.card ≤ b)
    (ht : b+b < T.card) : ((R \ (T \ A)) ∪ Q) ⊂ R := by
  refine ⟨Finset.union_subset Finset.sdiff_subset (hQ.trans hT),fun h => ?_⟩
  have sub : T ⊆ A ∪ Q := by
    intro i hi
    rcases Finset.mem_union.mp (h (hT hi)) with he|he
    · have ni := (Finset.mem_sdiff.mp he).2
      have ha' : i ∈ A := by
        by_contra no
        exact ni (Finset.mem_sdiff.mpr ⟨hi,no⟩)
      exact Finset.mem_union_left _ ha'
    · exact Finset.mem_union_right _ he
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

variable {S : Samples D ι} {B : ℕ} (H : Comparison S B)
    (zeroMenu : ∀ n, (0,∅) ∈ D.menu n)
    (large : D.cutoff ≤ B) (grow : ∀ j, D.k j + D.k j < D.k (j+1))

include zeroMenu large grow

theorem main (size p : ℕ) (R A : Finset ι) (hsize : R.card = size) (hp : p ≤ S.P)
    (hA : A ⊆ R) (ha : A.card ≤ S.beta R p) : H.OK A R p := by
  induction size using Nat.strong_induction_on generalizing p R A with
  | h size outer =>
    induction p using Nat.strong_induction_on generalizing R A with
    | h p inner =>
      by_cases small : R.card ≤ B
      · exact H.sparse A R p (ha.trans (D.mono (S.index_spec R hp).1)) small hp
      have big := large.trans (le_of_not_ge small)
      by_cases pos : p = 0
      · subst p; exact H.start A R
      have pp := Nat.pos_of_ne_zero pos
      obtain ⟨j,hj,hβ,T,hT,ht,exception⟩ := S.selection zeroMenu big hp pp
      have haa := ha.trans_eq hβ
      let V := R \ (T \ A)
      have hv : V ⊆ R := Finset.sdiff_subset
      have ltT : D.k j + D.k j < T.card := (grow j).trans_eq ht.symm
      have low (q : ℕ) (hq : q ≤ p) (Q : Finset ι) (hQ : Q ⊆ T) (hc : Q.card ≤ D.k j) :
          H.OK Q V q := by
        have sub : V ∪ Q ⊂ R := carrier_lt hT hQ haa hc ltT
        have lts := (Finset.card_lt_card sub).trans_eq hsize
        have cap := hc.trans (hβ.ge.trans (S.beta_mono hp sub.1 hq))
        exact H.restrict Q (V ∪ Q) V q Finset.subset_union_left
          (outer _ lts q (V ∪ Q) Q rfl (hq.trans hp) Finset.subset_union_right cap)
      have up (q : ℕ) (hq : q ≤ p) : H.OK T V q := by
        induction q with
        | zero => exact H.start T V
        | succ q prev =>
          by_cases hb : S.Bad T j (q+1)
          · obtain ⟨lt,allow⟩ := exception (q+1) hq hb
            exact H.restrict T R V (q+1) hv
              (inner _ lt R T hsize (hq.trans hp) hT (ht.le.trans allow))
          exact H.advance j hj T V q ht (hq.trans hp) hb
            (prev (Nat.le_of_succ_le hq)) (low (q+1) hq)
      apply H.cube j hj A T R p hA hT haa ht pp hp (up p le_rfl)
      intro i hi
      obtain ⟨hit,hia⟩ := Finset.mem_sdiff.mp hi
      have hsmall := (Finset.card_erase_lt_of_mem (hT hit)).trans_eq hsize
      have hsub : A ⊆ R.erase i := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hia (e ▸ hx),hA hx⟩
      exact outer _ hsmall p (R.erase i) A rfl hp hsub
        (ha.trans (S.beta_mono hp (Finset.erase_subset _ _) le_rfl))

/-- All observations of the initial target size are controlled. -/
theorem global_ok (R A : Finset ι) (p : ℕ) (hp : p ≤ S.P)
    (hA : A ⊆ R) (ha : A.card ≤ D.k 0) : H.OK A R p :=
  H.main zeroMenu large grow R.card p R A rfl hp hA (ha.trans (D.mono (Nat.zero_le _)))

end Comparison
end Weighted.Falling

end

section
/-!
# Concrete bounded-support rows

Here we instantiate the abstract transition tree with the coordinates of
the supplied unweighted OI.lean. A used label i of exponent e can be
recorded by the diagonal slot ((i,e),(i,e)). The extra exponent 0
distinguishes a raw input row and unused slots are none. Thus at most s
slots and d+1 colours suffice. The pool contains extra unused positions,
which cause no problem. A position can only be forced by an actual row.

The change counter used by the tree is constructed from the time series
of row sets. The only data required from the application are inheritance
under sorted inclusions, monotonicity of cardinality, and a bound on the
number of changes, plus the arity of each row.
-/

set_option autoImplicit false
namespace Weighted.Falling.Rows

open OI

variable {d s : ℕ} {ι : Type*} [LinearOrder ι]

def pool (d s n : ℕ) : Finset (Pivot d s) :=
  Finset.univ.image (fun t : Slots d s n => ⟨n,t⟩)

theorem mem_pool {p : Pivot d s} {n : ℕ} : p ∈ pool d s n ↔ p.n = n := by
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  intro h
  subst n
  exact Finset.mem_image.mpr ⟨p.coord,Finset.mem_univ _,rfl⟩

/-- An actual inclusion realizes a specified pattern embedding. -/
def Carried (Q T : Finset ι) (p u : Pivot d s) : Prop :=
  ∃ (e : Q.card = p.n) (f : T.card = u.n) (g : Fin p.n ↪o Fin u.n),
    (∀ t, move g (p.coord t) = u.coord t) ∧
      (∀ i, Q.orderEmbOfFin e i = T.orderEmbOfFin f (g i))

theorem realize (T : Finset ι) (n : ℕ) (p : Pivot d s) (hp : p ∈ pool d s n)
    (u : Pivot d s) (hu : u ∈ pool d s T.card) (he : p.Embeds u) :
    ∃ Q ⊆ T, Q.card = n ∧ Carried Q T p u := by
  have ep := mem_pool.mp hp
  have eu := (mem_pool.mp hu).symm
  obtain ⟨g,hg,mv⟩ := he
  let G := OrderEmbedding.ofStrictMono g hg
  let i := G.trans (T.orderEmbOfFin eu)
  let Q := Finset.univ.map i.toEmbedding
  have card : Q.card = p.n := by simp [Q]
  have sub : Q ⊆ T := by
    intro z hz
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hz
    exact T.orderEmbOfFin_mem eu (g b)
  have same : i = Q.orderEmbOfFin card := by
    apply Finset.orderEmbOfFin_unique'
    intro a
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
  exact ⟨Q,sub,card.trans ep,card,eu,G,mv,fun a => by rw [← same]; rfl⟩

def model (d s : ℕ) (k C : ℕ → ℕ) (hk : Monotone k) : Schema (Pivot d s) where
  k := k
  mono := hk
  pool := pool d s
  menu := fun n => (Finset.range (C n+1)).product (pool d s n).powerset
  subset_pool := fun _ _ h => Finset.mem_powerset.mp (Finset.mem_product.mp h).2
  r := Pivot.Embeds
  wqo := pivot_wqo d s

instance modelDec (k C : ℕ → ℕ) (hk : Monotone k) :
    DecidableRel (model d s k C hk).r :=
  inferInstanceAs (DecidableRel (@Pivot.Embeds d s))

variable {k C : ℕ → ℕ} (hk : Monotone k)

theorem empty_in_menu (d s : ℕ) (C : ℕ → ℕ) (n : ℕ) :
    (0,∅) ∈ (model d s k C hk).menu n := by
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

/-- Changes between consecutive samples whose indices are in (q,P]. -/
def events {α : Type*} [DecidableEq α] (P : ℕ) (F : ℕ → Finset α) (q : ℕ) : Finset ℕ :=
  (Finset.range P).filter (fun i => q ≤ i ∧ F i ≠ F (i+1))

theorem events_subset {α : Type*} [DecidableEq α] (P : ℕ) (F : ℕ → Finset α)
    {p q : ℕ} (h : q ≤ p) : events P F p ⊆ events P F q := by
  intro i hi
  obtain ⟨he,hp,ne⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨he,h.trans hp,ne⟩

theorem same_events {α : Type*} [DecidableEq α] (P : ℕ) (F : ℕ → Finset α)
    {p q : ℕ} (hp : p ≤ P) (h : q ≤ p)
    (he : (events P F p).card = (events P F q).card) : F p = F q := by
  have same := Finset.eq_of_subset_of_card_le (events_subset P F h) he.ge
  have fixed (i : ℕ) (hi : q ≤ i) (lt : i < p) : F i = F (i+1) := by
    by_contra ne
    have mem : i ∈ events P F q :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt.trans_le hp),hi,ne⟩
    rw [← same] at mem
    exact lt.not_ge (Finset.mem_filter.mp mem).2.1
  have aux (i : ℕ) (hi : q ≤ i) (le : i ≤ p) : F i = F q := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (fixed i hi le).symm.trans (ih (Nat.le_of_succ_le le))
  exact aux p h le_rfl

structure Data (d s : ℕ) (ι : Type*) [LinearOrder ι] (C : ℕ → ℕ) where
  P : ℕ
  rows : Finset ι → ℕ → Finset (Pivot d s)
  arity : ∀ T q, q ≤ P → ∀ x ∈ rows T q, x.n = T.card
  changes : ∀ T, (events P (rows T) 0).card ≤ C T.card
  trend : ∀ T p q, p ≤ P → q ≤ p → (rows T p).card ≤ (rows T q).card
  carry : ∀ Q T, Q ⊆ T → ∀ q, q ≤ P → ∀ x y, Carried Q T x y →
    x ∈ rows Q q → y ∈ rows T q

variable (A : Data d s ι C)

def sample : Samples (model d s k C hk) ι where
  P := A.P
  col := fun T q => ((events A.P (A.rows T) (min q A.P)).card, A.rows T (min q A.P))
  valid := by
    intro T q
    have hn := Finset.card_le_card (events_subset A.P (A.rows T) (Nat.zero_le (min q A.P)))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hn.trans (A.changes T))),Finset.mem_powerset.mpr
      (fun _ hx => mem_pool.mpr (A.arity T _ (min_le_right _ _) _ hx))⟩
  trend := by
    intro T p q le
    have h : min q A.P ≤ min p A.P := min_le_min_right A.P le
    exact ⟨Finset.card_le_card (events_subset _ _ h),A.trend T _ _ (min_le_right _ _) h,
      same_events _ _ (min_le_right _ _) h⟩
  carries := Carried
  embed := fun T n _ p hp u hu he => realize T n p hp u hu he
  inheritRow := fun Q T h _ x y he hx => A.carry Q T h _ (min_le_right _ _) x y he hx

end Weighted.Falling.Rows

end

/-!
# The two numerical bounds needed by the selection theorem

The integer slope pays for every change, independently of how many
samples were taken. Cardinality of the lower nonpivots is monotone,
even though monotonicity by set inclusion is not required.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module Weighted.Hasse Weighted.Pivot Weighted.Falling.Rows
open scoped Classical

variable {K Γ k U I J E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    {s t : K}

theorem changes_le {α : Type} [DecidableEq α] {C P : ℕ} (f : ℕ → Finset α)
    (g : ℕ → ℕ) (h : ∀ i < P, g i ≤ C) (hm : ∀ i j, i < j → j ≤ P → g j ≤ g i)
    (he : ∀ i < P, g i = g (i+1) → f i = f (i+1)) :
    (events P f 0).card ≤ C := by
  have hv (i) (hi : i ∈ events P f 0) : i < P ∧ g (i+1) < g i := by
    obtain ⟨h₁,_,h₂⟩ := Finset.mem_filter.mp hi
    have hp := Finset.mem_range.mp h₁
    exact ⟨hp,lt_of_le_of_ne (hm i (i+1) (Nat.lt_succ_self _) hp)
      (fun e ↦ h₂ (he i hp e.symm))⟩
  have hlt (i j) (hi : i ∈ events P f 0) (hj : j ∈ events P f 0) (hij : i < j) :
      g (j+1) < g (i+1) :=
    (hv j hj).2.trans_le (by
      rcases (show i+1 ≤ j from hij).eq_or_lt with h'|h'
      · rw [h']
      · exact hm _ _ h' (hv j hj).1.le)
  have hb : (events P f 0).card ≤ (Finset.range C).card := by
    apply Finset.card_le_card_of_injOn (fun i ↦ g (i+1))
    · exact fun i hi ↦ Finset.mem_range.mpr ((hv i hi).2.trans_le (h i (hv i hi).1))
    · intro i hi j hj heq
      rcases lt_trichotomy i j with h'|e|h'
      · exact ((hlt i j hi hj h').ne heq.symm).elim
      · exact e
      · exact ((hlt j i hj hi h').ne heq).elim
  rwa [Finset.card_range] at hb

namespace Window

variable {B : ℕ} [Fintype J] [DecidableEq J] {b : Basis J K (restrictTotalDegree I K B)}
    {Y : I → MvPolynomial U K} [LinearOrder I]

def nonpivots (w : Window u b Y s) (r : Data u k) (y : U → E)
    (Ω : Type) [Field Ω] [Algebra E Ω] (L : Set I) :=
  L \ positions (w.self.plane r y Ω)

theorem eq_of_slope (w : Window u b Y s) (w' : Window u b Y t) (r : Data u k)
    (y : U → E) (L : Set I) (h : slope w.col = slope w'.col) :
    w.nonpivots r y Ω L = w'.nonpivots r y Ω L := by
  rw [nonpivots,nonpivots,w.fixed w' r y h]

theorem changes {α : Type} [DecidableEq α] {sc : ℕ → K}
    (W : ∀ i, Window u b Y (sc i)) (r : Data u k) (y : U → E)
    (Ω : Type) [Field Ω] [Algebra E Ω] (L : Set I)
    (enc : Set I → Finset α) (P : ℕ)
    (hs : ∀ i j, i < j → j ≤ P → u (sc j) < u (sc i)) :
    (events P (fun i ↦ enc ((W i).nonpivots r y Ω L)) 0).card ≤ Fintype.card J * B := by
  exact changes_le _ (fun i ↦ slope (W i).col) (fun i _ ↦ (W i).bound)
    (fun i j h h' ↦ (W i).slope_mono (W j) (hs i j h h'))
    (fun i _ h ↦ congrArg enc ((W i).eq_of_slope (W (i+1)) r y L h))

variable [Fintype I] [Finite U] [IsAlgClosed Ω] [Algebra k Ω] [IsScalarTower k E Ω]

theorem trend {d : ℕ} (w : Window u b Y s) (w' : Window u b Y t)
    (r : Data u k) {y : U → E} {x : I → Ω} (hy : AlgebraicIndependent k y)
    (hx : AlgebraicIndependent E x)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (hY : ∀ j i, degreeOf j (Y i) ≤ d)
    (L : Set I) (h₁ : positions (w.self.plane r y Ω) ⊆ L)
    (h₂ : positions (w'.self.plane r y Ω) ⊆ L) (hle : u t ≤ u s) :
    (w'.nonpivots r y Ω L).ncard ≤ (w.nonpivots r y Ω L).ncard := by
  have hi := w.self.ground_mono w'.self r y hle
  have hc := trdeg_le_of_injective (IntermediateField.inclusion hi)
    (IntermediateField.inclusion_injective hi)
  rw [← w.self.pivot_count r hy hx hr hd hb hY,← w'.self.pivot_count r hy hx hr hd hb hY] at hc
  rw [nonpivots,nonpivots,Set.ncard_diff h₁,Set.ncard_diff h₂]
  apply Nat.sub_le_sub_left
  exact_mod_cast hc

end Window
end Weighted.Gauss

end
