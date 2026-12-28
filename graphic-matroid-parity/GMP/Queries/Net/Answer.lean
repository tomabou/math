import GMP.Queries.Net.Observe

/-!
# Odd-walk reporting

For each state the same comparison index supports every query
with a valid potential decomposition. A hit gives the complete
short list of occurrences. A miss reduces the problem to the
representatives now present in the journals.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic
open Keys (Label positions Bit)

variable {A Y : Type} {M F N d h : ℕ} {rate : ℕ → ℕ}
  {v : Multiset (Row A)} {t : Keys.Test (Label d A) Y}
  {u : Snapshot d A} {s : Network d A}

def reports (d : ℕ) (t : Keys.Test (Label d A) Y) (p : ℕ → A → Y → Bit) :=
  ∀ (h : ℕ) x y, t.Hit h x y ↔ ((positions d original x).map (fun a => p h a y)).sum ≠ 0

def Raw (v : Multiset (Row A)) (r g : A → Bit) (pot : ℕ → Bit) :=
  ∀ x ∈ v, r x.2.2.2 = g x.2.2.2 + pot x.2.1 + pot x.2.2.1

structure Response (d : ℕ) (v : Multiset (Row A)) (P : Multiset A)
    (r : A → Bit) (out : Maybe (Label d A)) : Prop where
  active : out.1 = true → ∀ x ∈ positions d original out.2, x ∈ expand original v
  witness : out.1 = true → ∃ x ∈ positions d original out.2, r x ≠ 0
  reduce : out.1 = false → (∀ x ∈ P, r x = 0) → ∀ x ∈ expand original v, r x = 0

theorem Valid.answer (g : Valid M F N h d t 0 u s v)
    (w : Keys.Index.Works (viewTest t) rate) (pos : 0 < F)
    (l : Legal M F 0 N original v) (cover : N ≤ F^d)
    {p : ℕ → A → Y → Bit} (ok : reports d t p) :
    ∃ now : Snapshot d A, Carries M d s u now ∧
      (members d original now).card + N*F ≤ N*F*2^d ∧
      (∀ x ∈ members d original now, x ∈ expand original v) ∧
      ∀ (b : Label d A) (y : Y) (r : A → Bit) (pot : ℕ → Bit),
        Raw v r (fun x => p h x y) pot →
        let z := seek d t b (s,y)
        z.1.1 = s ∧ Response d v (members d original now) r z.1.2 ∧ z.2 ≤ rate h+3 := by
  obtain ⟨now,last,carry,shape,c⟩ := g.observe w pos l
  have origin := shape.origin pos l
  refine ⟨now,carry,by simpa using (shape.size pos l).1,origin.1,?_⟩
  intro b y r pot raw
  let z := seek d t b (s,y)
  have q := shape.query (p := pot) (r := r) (g := fun x => p h x y) pos l cover raw
  have a := c b y
  have d₁ (yes : z.1.2.1 = true) :
      ∃ w ∈ last.map (render (positions d original)),
        w.rows = positions d original z.1.2.2 ∧ Digit.score (fun x => p h x y) w ≠ 0 := by
    obtain ⟨⟨x,hx,e⟩,ht⟩ := a.2.1.sound yes
    refine ⟨_,Multiset.mem_map.mpr ⟨x,hx,rfl⟩,congrArg _ e,?_⟩
    change ((positions d original x.2.2.2).map (fun i => p h i y)).sum ≠ 0
    rw [e]
    exact (ok _ _ _).mp ht
  refine ⟨a.1,⟨?_,?_,?_⟩,a.2.2⟩
  · intro yes x hx
    obtain ⟨w,hw,e,_⟩ := d₁ yes
    exact origin.2 w hw _ (e.symm ▸ hx)
  · intro yes
    obtain ⟨w,hw,e,k⟩ := d₁ yes
    obtain ⟨x,hx,_,nz⟩ := q.witness w hw k
    exact ⟨x,e ▸ hx,nz⟩
  · intro no zero
    apply q.complete zero
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hw
    by_contra ne
    exact (a.2.1.missed no) _ ⟨⟨x,hx,rfl⟩,(ok _ _ _).mpr ne⟩

theorem from_choice {D : Keys.Choice A Y} {p : ℕ → A → Y → Bit}
    (k : Keys.Realizes D p) (x : Scalar Bit A) (y : Scalar Bit Y) (d : ℕ) :
    reports d (Keys.Choice.walk d D).nz p ∧
    ∃ rate, Keys.Index.Works (viewTest (Keys.Choice.walk d D).nz) rate := by
  have q := k.walk_original x y d
  have a := label_scalar x d
  exact ⟨q.nonzero,Keys.Index.dynamic (.pair .index (.pair .index a)) y (view_small q.left a y)⟩

end GMP.Queries.Net
