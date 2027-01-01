import FastLDMI.Blocking.WordSelect

/-!
The doubled grade convention. A choice is split into two records,
so the contact grade is even. Positions outside the table may be
padded with isolated vertices. A history is a pair of persistent
lists of record positions, one from each direction of the sweep.
-/

namespace FastLDMI.Blocking.Layers
open LDMI Pf Finset Records

variable {U V K : Type} [Field K]

structure Plane (R : Records U K) (o : U) (h : ℕ) : Prop where
  even : R.D = 2 * (h:ℤ)
  nonneg : 0 ≤ R.g o
  low : R.g o < (h:ℤ)
  bottom : ∀ i ∈ R.E, R.g o < R.g i
  scope : ∀ ⦃i j⦄, Edge R.A i j → i = o ∨ i ∈ R.E
  invol : ∀ i, R.m (R.m i) = i

abbrev Track (U : Type) := List U × List U
abbrev Entry (U V K : Type) := Word.Token V K (Track U)
abbrev Steps (U : Type) := U → Option (List U)
abbrev Arc (U : Type) := Forest.Branch U (List U)
abbrev Label (U : Type) := Forest.Note U U (List U)

variable {R : Records U K} {o i j x y : U} {h : ℕ} {t : ℤ}

theorem Plane.base (a : Plane R o h) : 2 * R.g o ≤ R.D := by
  have := a.low; rw [a.even]; omega

theorem Plane.top (a : Plane R o h) (hi : i ∈ R.E) : R.g i ≤ R.D-R.g o := by
  have g := R.record hi
  have u := a.bottom _ (R.paired.mem hi)
  omega

theorem Plane.absent (a : Plane R o h) : o ∉ R.E :=
  fun e => lt_irrefl _ (a.bottom _ e)

theorem Plane.in_record (a : Plane R o h) (edge : Edge R.A i j) (gt : R.g o < R.g i) :
    i ∈ R.E := (a.scope edge).resolve_left (by rintro rfl; omega)

variable [DecidableEq U]

def parse (m : U → U) : List U → Finset U
  | [] => ∅
  | x::L => {x,m x} ∪ parse m L

def records (m : U → U) (p : Track U) := parse m p.1 ∪ parse m p.2

def sequence (e : Arc U) := e.1.1::e.1.2::e.2

structure Path (R : Records U K) (o u : U) (L : List U) : Prop where
  trail : R.Trail o u (parse R.m L)
  length : (L.length:ℤ) = R.g u - R.g o

structure Seen (R : Records U K) (o : U) (P : Steps U) (t : ℤ) : Prop where
  valid : ∀ x L, P x = some L → Path R o x L ∧ R.g x ≤ t
  full : ∀ x, R.g x ≤ t → R.Reach o x → ∃ L, P x = some L

theorem Path.start (a : Plane R o h) : Path R o o [] :=
  ⟨.start _ a.base,by simp⟩

theorem Path.step {L : List U} (p : Path R o i L) (hx : x ∈ R.E)
    (g : R.g x = R.g i + 1) (lo : 2*R.g x ≤ R.D) (e : Edge R.A i (R.m x)) :
    Path R o x (x::L) where
  trail := by rw [parse,union_comm]; exact p.trail.append hx g lo e
  length := by have := p.length; simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega

theorem Seen.complete (a : Plane R o h) {P : Steps U} (p : Seen R o P h) (x : U) :
    (P x).isSome ↔ R.Reach o x := by
  constructor
  · intro s
    obtain ⟨L,e⟩ := Option.isSome_iff_exists.mp s
    exact ⟨_,(p.valid x L e).1.trail⟩
  · rintro ⟨Q,u⟩
    have g := u.end_low
    rw [a.even] at g
    exact Option.isSome_iff_exists.mpr (p.full _ (by omega) ⟨Q,u⟩)

variable [Fintype U]

structure GoldArc (R : Records U K) (t : ℤ) (e : Arc U) : Prop where
  valid : R.Gold t e.1.1 e.1.2 (parse R.m (sequence e))
  length : ((sequence e).length:ℤ) = 2*t-R.D

theorem GoldArc.edge {e : Arc U} (v : GoldArc R t e) : R.Adj t e.1.1 e.1.2 :=
  ⟨_,v.valid⟩

def active (m : U → U) (P : Steps U) (x : U) := (P (m x)).isSome

structure Net (R : Records U K) (P : Steps U) (t : ℤ) (F : List (Arc U)) : Prop where
  valid : ∀ e ∈ F, GoldArc R t e
  covers : Forest.Covers (fun i => active R.m P i) (Forest.arcs F) (R.Adj t)
  sparse : Forest.Induced F

variable [DecidableEq V] {rows : U → Word V K}

def values (rows : U → Word V K) := fun i => Word.decode (rows i)

structure FitPair (R : Records U K) (o : U) (rows : U → Word V K) : Prop where
  ok : ∀ {t u x y}, R.Reach o u → R.g u = R.D-t → R.Adj t x y →
    (Edge R.A u x ∨ Edge R.A u y) → Word.Compatible (rows y) (rows x)

structure Realized (R : Records U K) (o : U) (rows : U → Word V K)
    (t : ℤ) (e : Entry U V K) : Prop where
  group : R.tailGroup o (records R.m e.2)
  count : ((records R.m e.2).card:ℤ) = 2*(t-R.g o)
  length : ((e.2.1.length + e.2.2.length:ℕ):ℤ) = t-R.g o
  direction : Ray (R.emit (values rows) o (records R.m e.2)) (Word.vector e)

variable [Fintype V]

def Detect (R : Records U K) (o : U) (rows : U → Word V K) (t : ℤ) (z : V → K) :=
  ∃ P, R.tailGroup o P ∧ (P.card:ℤ) = 2*(t-R.g o) ∧
    test z (R.emit (values rows) o P) ≠ 0

structure Spans (R : Records U K) (o : U) (rows : U → Word V K)
    (t : ℤ) (L : List (Entry U V K)) : Prop where
  realized : ∀ e ∈ L, Realized R o rows t e
  detects : ∀ z, Detect R o rows t z → ¬ Word.Silent z L

structure Output (R : Records U K) (o : U) (rows : U → Word V K)
    (t : ℤ) (L : List (Entry U V K)) : Prop extends Spans R o rows t L where
  used : ∀ e ∈ L, ∃ x, Word.vector e x ≠ 0
  bound : ∀ S : Finset V, (∀ i, R.g i = t → Supp S (Word.decode (rows i))) → L.length ≤ S.card

end FastLDMI.Blocking.Layers
