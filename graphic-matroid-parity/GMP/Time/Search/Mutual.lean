import GMP.Time.Search.MergeTree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Mutual minima and reservations

The low side arrives in increasing key order. High vertices may arrive
in any order. A reservation can be issued only while its endpoints are
mutual minima in distinct components. The counting argument will not
assume that all possible reservations are issued, nor that a reserved
edge is itself chosen for the subsequent union.
-/

namespace GMP.Search

/-- One assignment of an edge to its first connecting join. -/
structure Reservation where
  x : ℕ
  y : ℕ
  issued : ℕ
  release : Cell
  deriving DecidableEq, Repr

/-- A local graph on the leaves of a merge tree. Arrival is measured on
the same clock as the joins. Unactivated leaves can be added when the
forest is completed after the last event. -/
structure LocalGraph (T : MergeTree) where
  valid : T.Valid
  edge : ℕ → ℕ → Prop
  birth : ℕ → ℕ
  highKey : ℕ → ℕ
  lowKey : ℕ → ℕ
  highInj : Function.Injective highKey
  lowInj : Function.Injective lowKey
  ordered : ∀ {x y x' y'}, edge x y → edge x' y' →
    birth y < birth y' → lowKey y < lowKey y'
  live : ∀ {u x}, u ∈ T.cells 0 → u.Contains x → birth x ≤ u.date

namespace LocalGraph

variable {T : MergeTree} (G : LocalGraph T)

def Eligible (t x y : ℕ) : Prop :=
  G.edge x y ∧ G.birth x ≤ t ∧ G.birth y ≤ t ∧ ¬T.Connected t x y

/-- Both endpoints point to each other at the time of issue. -/
structure Issued (e : Reservation) : Prop where
  cell : e.release ∈ T.cells 0
  cross : e.release.Cross e.x e.y
  eligible : G.Eligible e.issued e.x e.y
  from_high : ∀ y, G.Eligible e.issued e.x y → G.lowKey e.y ≤ G.lowKey y
  from_low : ∀ x, G.Eligible e.issued x e.y → G.highKey e.x ≤ G.highKey x

/-- An actual set of issued reservations, with no pair issued twice. -/
structure Ledger (S : Finset Reservation) : Prop where
  issued : ∀ e ∈ S, G.Issued e
  unique : ∀ {e f}, e ∈ S → f ∈ S → e.x = f.x → e.y = f.y → e = f

variable {G} {S : Finset Reservation} {e f : Reservation}

theorem Issued.before (h : G.Issued e) : e.issued < e.release.date := by
  have hn := h.eligible.2.2.2
  rw [MergeTree.connected_iff G.valid h.cell h.cross] at hn
  exact lt_of_not_ge hn

theorem Issued.available (h : G.Issued e) {t : ℕ} (hx : G.birth e.x ≤ t)
    (hy : G.birth e.y ≤ t) (hd : t < e.release.date) : G.Eligible t e.x e.y :=
  ⟨h.eligible.1,hx,hy,fun hc => hd.not_ge
    ((MergeTree.connected_iff G.valid h.cell h.cross t).mp hc)⟩

theorem Issued.still (h : G.Issued e) {t : ℕ} (h₁ : e.issued ≤ t)
    (h₂ : t < e.release.date) : G.Eligible t e.x e.y :=
  h.available (h.eligible.2.1.trans h₁) (h.eligible.2.2.1.trans h₁) h₂

theorem Issued.sizes (h : G.Issued e) :
    0 < e.release.width ∧ e.release.width ≤ T.count ∧
    e.x < T.count ∧ e.y < T.count := by
  have hb := MergeTree.bounds G.valid h.cell
  have hc := h.cross
  simp only [Cell.width, Cell.Cross, Cell.Contains] at *
  omega

/-- A high vertex cannot change low partners until its old reservation
is internal. This is the only step requiring ordered arrivals. -/
theorem Ledger.high_wait (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hx : e.x = f.x) (hne : e ≠ f) (ht : e.issued ≤ f.issued) :
    e.release.date ≤ f.issued := by
  have a := h.issued _ he
  have b := h.issued _ hf
  by_contra! hn
  have hlow : G.lowKey f.y ≤ G.lowKey e.y :=
    b.from_high _ (by rw [← hx]; exact a.still ht hn)
  have hbirth : G.birth f.y ≤ e.issued := by
    by_contra! hgt
    exact hlow.not_gt (G.ordered a.eligible.1 b.eligible.1 (a.eligible.2.2.1.trans_lt hgt))
  have hhigh : G.lowKey e.y ≤ G.lowKey f.y := by
    apply a.from_high
    rw [hx]
    exact b.available (by rw [← hx]; exact a.eligible.2.1) hbirth (ht.trans_lt b.before)
  exact hne (h.unique he hf hx (G.lowInj (le_antisymm hhigh hlow)))

/-- If the low vertex prefers a new high vertex before the old edge is
internal, the new vertex arrived strictly after the earlier issue. -/
theorem Ledger.overtake (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hy : e.y = f.y) (hne : e ≠ f) (ht : e.issued ≤ f.issued)
    (hu : f.issued < e.release.date) : e.issued < G.birth f.x := by
  have a := h.issued _ he
  have b := h.issued _ hf
  by_contra! hf'
  have hhigh : G.highKey f.x ≤ G.highKey e.x :=
    b.from_low _ (by rw [← hy]; exact a.still ht hu)
  have hlow : G.highKey e.x ≤ G.highKey f.x := by
    apply a.from_low
    rw [hy]
    exact b.available hf' (by rw [← hy]; exact a.eligible.2.2.1) (ht.trans_lt b.before)
  exact hne (h.unique he hf (G.highInj (le_antisymm hlow hhigh)) hy)

/-- For distinct reservations of the same high vertex the release
dates strictly increase, even if the search halts early. -/
theorem Ledger.high_order (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hx : e.x = f.x) (hne : e ≠ f) (ht : e.issued ≤ f.issued) :
    e.issued < f.issued ∧ e.release.date < f.release.date := by
  have h₁ := h.high_wait he hf hx hne ht
  exact ⟨(h.issued _ he).before.trans_le h₁,h₁.trans_lt (h.issued _ hf).before⟩

/-- The size and suffix size never decrease between assignments of x. -/
theorem Ledger.high_mono (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hx : e.x = f.x) (ht : e.issued ≤ f.issued) :
    e.release.width ≤ f.release.width ∧
    e.release.tailSize e.x ≤ f.release.tailSize f.x := by
  by_cases heq : e = f
  · subst f
    exact ⟨le_rfl,le_rfl⟩
  have a := h.issued _ he
  have b := h.issued _ hf
  have htime := (h.high_order he hf hx heq ht).2
  rw [← hx]
  exact MergeTree.ends_mono G.valid a.cell b.cell a.cross.1
    (by rw [hx]; exact b.cross.1) htime.le

end LocalGraph

end GMP.Search
