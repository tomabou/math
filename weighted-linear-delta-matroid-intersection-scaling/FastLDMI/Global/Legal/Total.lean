import FastLDMI.Global.Legal.Weights

/-! # The complete recorded volume and elementary running time -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

theorem Journey.quotaDims (h : E.Journey A b x y a ps) (s : E.Dimensions) : ps.length ≤ Scaling.quota E.n := by
  have lt : (E.live x).card ≤ E.n := (card_le_univ _).trans (by simpa using s.terms)
  have lv : x.tree.verts.card ≤ 2*E.n := (card_le_univ _).trans (by simpa using s.storage)
  exact h.partition.quota_le s.positive lt lv (Zone.rank_le E.data.M lt)

theorem Record.quotaDims (h : E.Record A b x y a ps) (s : E.Dimensions) : ps.length ≤ Scaling.quota E.n := by
  cases h with
  | go _ _ j => exact j.quotaDims s

theorem Record.finalDims (h : E.Record A b x y a ps) (s : E.Dimensions)
    (start : ∀ i, ((E.face x).marks i).z = (Scaling.base (Scaling.quota E.n) : ℤ)) :
    (∀ i, BoundedMark (Scaling.quota E.n) ((E.face y).marks i).z) ∧
      Minimum (Complete A) (marked b (fun i => ((E.face y).marks i).z)) (E.face y).origin := by
  have out := h.periods.finish (J:=Scaling.quota E.n) start
    (by simpa using h.quotaDims s) h.last.1.valid.certified h.last.2
  rw [realization_empty] at out
  exact out

theorem Record.spentDims (h : E.Record A b x y a ps) (s : E.Dimensions)
    (cmp : ∃ d, Complete A d ∧ (E.snap x).cost b d ≤
      (E.snap x).potential b + (allowance E.n (Scaling.quota E.n) : ℤ)) :
    ((ps.map Panel.charge).map Bill.spent).sum ≤ budget E.n (Scaling.quota E.n) :=
  h.periods.Z1 s.pairs (by simpa using h.quotaDims s) h.last.1.valid.certified
    (by rw [realization_empty]; exact cmp)



theorem Dimensions.medium (s : E.Dimensions) : E.data.M ≤ 4*E.n := by
  have h := Nat.mul_le_mul_left E.data.M E.data.large
  have sq := s.square
  rw [Nat.pow_two] at sq
  omega

theorem Book.local_boundDims (s : E.Dimensions) (h : E.Book A b w x y r a es)
    (rate : Rate E.data.M E.Q u f) (cap : (bill es).spent ≤ budget E.n (Scaling.quota E.n)) :
    E.n + E.data.M + stages E.data.M u w.zone es ≤
      localFactor E.n f * (E.n + (bill es).spent) := by
  have lim := s.medium
  have l : E.n ≤ f*E.n := by simpa using Nat.mul_le_mul_right E.n rate.pos
  have k : (bill es).spent ≤ f*(bill es).spent := by
    simpa using Nat.mul_le_mul_right (bill es).spent rate.pos
  unfold localFactor
  rw [Nat.add_mul,Nat.mul_assoc 5000000,Nat.mul_assoc 200,Nat.mul_add f,Nat.mul_add (Upper.levels E.n)]
  cases hi : w.zone.high with
  | true =>
    have top := h.upperDims s hi u cap
    rw [Nat.add_mul (5:ℕ),Nat.mul_assoc 4] at top
    omega
  | false =>
    have tail := h.lowerDims s hi rate
    rw [Nat.mul_assoc 4200003,Nat.mul_add] at tail
    omega

theorem Segment.boundDims (s : E.Dimensions) (h : E.Segment A b x y a p)
    (rate : Rate E.data.M E.Q u f) (cap : p.charge.spent ≤ budget E.n (Scaling.quota E.n)) :
    weight E.n E.data.M u p ≤ localFactor E.n f * (E.n + p.charge.spent) := by
  cases h with
  | run _ _ _ _ _ _ _ _ _ book =>
    simp only [weight,Bill.add_spent] at cap ⊢
    exact (book.local_boundDims s rate (by omega)).trans
      (Nat.mul_le_mul_left _ (by omega))

theorem Journey.boundDims (s : E.Dimensions) (h : E.Journey A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cap : spend ps ≤ budget E.n (Scaling.quota E.n)) :
    (ps.map (weight E.n E.data.M u)).sum ≤
      localFactor E.n f * (ps.length*E.n + spend ps) := by
  induction h with
  | done => simp
  | more step _ ih =>
    rw [spend_cons] at cap
    have k := step.boundDims s rate (by omega)
    have l := ih (by omega)
    rw [List.map_cons,List.sum_cons,List.length_cons,spend_cons,Nat.add_mul,Nat.one_mul]
    refine (Nat.add_le_add k l).trans ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

theorem Record.boundDims (s : E.Dimensions) (h : E.Record A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x) :
    whole E.n E.data.M u ps ≤ volume E.n f * E.n := by
  have qu := h.quotaDims s
  have cap : spend ps ≤ budget E.n (Scaling.quota E.n) := h.spentDims s cmp
  have med := s.medium
  cases h with
  | go _ _ j =>
    rw [whole,volume,Nat.add_mul,Nat.mul_assoc (localFactor ..),Nat.add_mul (Scaling.quota E.n)]
    apply Nat.add_le_add (by omega)
    refine (j.boundDims s rate cap).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ qu) cap

theorem Record.cycles_boundDims (s : E.Dimensions) (h : E.Record A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x) :
    cycles ps + 1 ≤ volume E.n f * E.data.M := by
  have le := (weight_least E.n E.data.M u ps).trans (h.boundDims s rate cmp)
  apply Nat.le_of_mul_le_mul_right _ E.data.large
  rw [Nat.mul_assoc,← Nat.pow_two]
  exact le.trans (Nat.mul_le_mul_left _ s.cover)

theorem Record.basic_boundDims (s : E.Dimensions) (h : E.Record A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x) :
    a.basic ≤ 190000 * volume E.n f * E.n^2 * E.data.M := by
  exact (h.basicDims s).trans ((Nat.mul_le_mul_right _ (h.cycles_boundDims s rate cmp)).trans
    (le_of_eq (by ring)))
end
end FastLDMI.Numeric.Dispatch.Engine
