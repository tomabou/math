import FastLDMI.Numeric.Dispatch.Period

/-!
# Execution and termination of a digit

The outer loop invokes whole observation periods until the live mask is
empty. A rank built from the two geometric counters and the terminal
zone proves termination. Both this rank and the mark budget occur only
in proofs. The program tests the live count alone.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)

def checks (x : Node t m X) := Clock.value (E.count x) + Clock.fields 2 1 1

inductive Rounds : Node t m X → Node t m X → Clock → Prop where
  | done (x : Node t m X) (empty : (E.count x).out = 0) :
      Rounds x x (E.checks x)
  | more {x v y a c} (live : 0 < (E.count x).out)
      (run : E.Epoch x v a) (tail : Rounds v y c) :
      Rounds x y (E.checks x+a+c)

inductive Digit : Node t m X → Node t m X → Clock → Prop where
  | go {x v y a c} (align : E.Align x v a) (rounds : E.Rounds v y c) :
      Digit x y (a+c)

def measure (x : Node t m X) := Quota.fuel 64 (E.live x).card +
  Quota.fuel 16 x.tree.verts.card + Zone.rank E.data.M (E.live x).card

variable {E} {x v y z : Node t m X} {a c : Clock} {p : Panel} {ps : List Panel}

theorem Rounds.unique (det : Deterministic E.op)
    (h : E.Rounds x y a) (g : E.Rounds x z c) : y = z ∧ a = c := by
  induction h generalizing z c with
  | done x empty =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | more live => omega
  | more live run _ ih =>
    cases g with
    | done _ empty => omega
    | more _ run' tail =>
      obtain ⟨rfl,rfl⟩ := run.unique det run'
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem Digit.unique (det : Deterministic E.op)
    (h : E.Digit x y a) (g : E.Digit x z c) : y = z ∧ a = c := by
  cases h with
  | go p q =>
    cases g with
    | go r s =>
      obtain ⟨rfl,rfl⟩ := p.unique det r
      obtain ⟨rfl,rfl⟩ := q.unique det s
      exact ⟨rfl,rfl⟩

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

theorem Segment.old (h : E.Segment A b x y a p) : E.Normal x A b := by
  cases h; assumption

theorem Segment.left (h : E.Segment A b x y a p) : 0 < x.tree.verts.card :=
  card_pos.mpr h.old.valid.shape.nonempty

theorem Segment.decreases (h : E.Segment A b x y a p) :
    E.measure y < E.measure x := by
  have live := card_le_card h.live
  have a := Quota.fuel_mono (d:=64) (by decide) live
  have b := Quota.fuel_mono (d:=16) (by decide) h.size
  have c := Zone.rank_mono E.data.M live
  unfold measure
  rcases h.drop with d|d|d
  · have := Quota.fuel_strict (by decide : 0 < 64) h.pos
      (m:=(E.live y).card) (by omega)
    omega
  · have := Quota.fuel_strict (by decide : 0 < 16) h.left
      (m:=y.tree.verts.card) (by omega)
    omega
  · omega

inductive Journey (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) :
    Node t m X → Node t m X → Clock → List Panel → Prop where
  | done (x) (ok : E.Normal x A b) (empty : E.live x = ∅) :
      Journey E A b x x (E.checks x) []
  | more {x v y a c p ps}
      (step : E.Segment A b x v a p) (tail : Journey E A b v y c ps) :
      Journey E A b x y (E.checks x+a+c) (p::ps)

theorem System.rounds (s : E.System A b) (ok : E.Normal x A b) :
    ∃ y a ps, E.Journey A b x y a ps := by
  suffices go : ∀ k, ∀ x, E.Normal x A b → E.measure x < k →
      ∃ y a ps, E.Journey A b x y a ps from go _ x ok (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro x n h; omega
  | succ k ih =>
    intro x n h
    by_cases done : E.live x = ∅
    · exact ⟨_,_,_,.done x n done⟩
    obtain ⟨u,a,p,step⟩ := s.epoch n (card_pos.mpr (nonempty_iff_ne_empty.mpr done))
    have lt := step.decreases
    obtain ⟨y,c,ps,q⟩ := ih u step.normal (by omega)
    exact ⟨_,_,_,.more step q⟩

namespace Journey

variable (h : E.Journey A b x y a ps)
include h

theorem rounds : E.Rounds x y a := by
  induction h with
  | done x _ e => exact .done _ (card_eq_zero.mpr e)
  | more step _ ih => exact .more step.pos step.epoch ih

theorem periods : Snapshot.Periods (realization A) b (E.snap x) (E.snap y)
    (ps.map Panel.charge) := by
  induction h with
  | done => exact .empty _
  | more step _ ih => exact step.periods ih

theorem last : E.Normal y A b ∧ E.live y = ∅ := by
  induction h with
  | done _ ok e => exact ⟨ok,e⟩
  | more _ _ ih => exact ih

theorem partition : Quota.Partition (E.live x).card x.tree.verts.card
    (Zone.rank E.data.M (E.live x).card) ps.length := by
  induction h with
  | done => exact .done _ _ _ _ (by simp)
  | @more x v y a c p ps step _ ih =>
    have l := card_le_card step.live
    rw [List.length_cons,Nat.add_comm]
    apply Quota.Partition.cut 1 (by decide) l step.size (Zone.rank_mono E.data.M l) _ ih
    rcases step.drop with d|d|d
    · exact Or.inl ⟨step.pos,d⟩
    · exact Or.inr (Or.inl ⟨step.left,d⟩)
    · exact Or.inr (Or.inr d)

theorem quota (s : E.System A b) : ps.length ≤ Scaling.quota E.n := by
  have lt : (E.live x).card ≤ E.n := (card_le_univ _).trans (by simpa using s.terms)
  have lv : x.tree.verts.card ≤ 2*E.n := (card_le_univ _).trans (by simpa using s.storage)
  exact h.partition.quota_le s.positive lt lv (Zone.rank_le E.data.M lt)

end Journey

/-- A complete proof record includes the first numerical normalization.
The initial and final snapshots keep the true terminal and support sets. -/
inductive Record (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) :
    Node t m X → Node t m X → Clock → List Panel → Prop where
  | go {x v y a c ps}
      (align : E.Align x v a) (same : E.snap v = E.snap x)
      (journey : E.Journey A b v y c ps) :
      Record E A b x y (a+c) ps

theorem System.total (s : E.System A b) (ok : E.Good x A b) :
    ∃ y a ps, E.Record A b x y a ps := by
  obtain ⟨v,a,align,n,eq,norm⟩ := s.align ok
  obtain ⟨y,c,ps,journey⟩ := s.rounds n
  refine ⟨_,_,_,.go align ?_ journey⟩
  rw [snap,snap,eq]
  exact Face.snap_eq norm.kept.equiv

namespace Record

variable (h : E.Record A b x y a ps)
include h

theorem digit : E.Digit x y a := by
  cases h with
  | go align _ j => exact .go align j.rounds

theorem last : E.Normal y A b ∧ E.live y = ∅ := by
  cases h with
  | go _ _ j => exact j.last

theorem periods : Snapshot.Periods (realization A) b (E.snap x) (E.snap y)
    (ps.map Panel.charge) := by
  cases h with
  | go _ e j => rw [← e]; exact j.periods

theorem quota (s : E.System A b) : ps.length ≤ Scaling.quota E.n := by
  cases h with
  | go _ _ j => exact j.quota s

theorem final (s : E.System A b)
    (start : ∀ i, ((E.face x).marks i).z = (Scaling.base (Scaling.quota E.n) : ℤ)) :
    (∀ i, BoundedMark (Scaling.quota E.n) ((E.face y).marks i).z) ∧
      Minimum (Complete A) (marked b (fun i => ((E.face y).marks i).z)) (E.face y).origin := by
  have out := h.periods.finish (J:=Scaling.quota E.n) start
    (by simpa using h.quota s) h.last.1.valid.certified h.last.2
  rw [realization_empty] at out
  exact out

theorem spent (s : E.System A b)
    (cmp : ∃ d, Complete A d ∧ (E.snap x).cost b d ≤
      (E.snap x).potential b + (allowance E.n (Scaling.quota E.n) : ℤ)) :
    ((ps.map Panel.charge).map Bill.spent).sum ≤ budget E.n (Scaling.quota E.n) :=
  h.periods.Z1 s.pairs (by simpa using h.quota s) h.last.1.valid.certified
    (by rw [realization_empty]; exact cmp)

end Record
end FastLDMI.Numeric.Dispatch.Engine
