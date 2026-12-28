import GMP.Time.Search.WeightedSplit

/-!
# Predecessor entries for a one-hole region

Only the starts of nonempty intervals produce insertions. Their
order of insertion during a split is immaterial.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry GMP.Cost GMP.Queries.Digit

abbrev Directory := ℕ → ℕ × ℕ

def interval (s : Store) (p : Shape) (t : ℕ) :=
  if t = 0 then (corners s p).1 else (corners s p).2

def start (s : Store) (p : Shape) (e : ℕ) :=
  if e < (corners s p).1.2 then (corners s p).1.1 else (corners s p).2.1

def Owner (s : Store) (f : Directory) (i : ℕ) (p : Shape) :=
  ∀ e, region s p e → f e = (start s p e,i)

def Mark (s : Store) (p : Shape) (x : ℕ) :=
  ∃ t < 2, x = (interval s p t).1 ∧ x < (interval s p t).2

variable {s : Store} {N K H i j e x : ℕ} {p q : Shape} {f : Directory}
    (l : GMP.Near.Physical s N K H) (g : Good s K p)
include l g

theorem mark (h : region s p e) :
    start s p e ≤ e ∧ Mark s p (start s p e) := by
  have o := (ordered l g).between
  have := (inside_iff l g e).mp h
  unfold start
  split
  · exact ⟨by unfold inside at this; omega,0,by decide,rfl,
      show (corners s p).1.1 < (corners s p).1.2 by unfold inside at this; omega⟩
  · exact ⟨by unfold inside at this; omega,1,by decide,rfl,
      show (corners s p).2.1 < (corners s p).2.2 by unfold inside at this; omega⟩

theorem Mark.self (h : Mark s p x) : region s p x ∧ start s p x = x := by
  have o := (ordered l g).between
  rw [inside_iff l g]
  obtain ⟨t,_,rfl,hx⟩ := h
  unfold interval at *
  split at hx <;> rename_i test
  · simp [start,inside,test,hx]
  · simp [start,inside,test,hx,not_lt.mpr o]

theorem span_start (h : region s p e) (a : start s p e ≤ x) (b : x ≤ e) :
    region s p x ∧ start s p x = start s p e := by
  rw [inside_iff l g] at h ⊢
  have := (ordered l g).between
  unfold start inside at *
  split_ifs at * <;> omega

theorem first (_h : region s p e) (a : region s p x) (b : x ≤ e)
    (dense : ∀ y, x ≤ y → y ≤ e → region s p y) : start s p e ≤ x := by
  obtain ⟨_,_,mid,_,_,apart⟩ := ordered l g
  have test := dense (corners s p).1.2
  rw [inside_iff l g] at _h a
  simp only [inside_iff l g,inside] at test
  unfold start
  unfold inside at _h a
  split <;> omega

theorem contained (qg : Good s K q) (sub : ∀ e, region s q e → region s p e)
    (h : region s q e) : start s p e ≤ start s q e := by
  obtain ⟨le,m⟩ := mark l qg h
  exact first l g (sub e h) (sub _ (m.self l qg).1) le
    (fun x a b => sub _ (span_start l qg h a b).1)

omit l g in
theorem Owner.overlap (o : Owner s f i p) (v : Owner s f j q)
    (a : region s p e) (b : region s q e) : i = j :=
  congrArg Prod.snd ((o _ a).symm.trans (v _ b))

end GMP.Search.Parcel

