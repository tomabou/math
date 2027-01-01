import FastLDMI.World.Shift

/-! # A detected pair belongs to one location -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Motion Port
noncomputable section
variable {V R K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {x : Bed V K} {L : Matrix V V K}
  {t d : Finset V} {m : V → V} {i j : V} {B : Matrix V V K}
  {g : V → R} {f : R → R → ℤ}

section
open scoped Classical

omit [Fintype V] in
theorem spread_at (fixed : ∀ i, g (m i) = g i)
    (x : R) (d : Finset V) :
    (spread m d).filter (fun i => g i = x) =
      spread m (d.filter (fun i => g i = x)) := by
  ext j; simp only [mem_filter,spread_mem]
  constructor
  · rintro ⟨(⟨k,a,rfl⟩|e),h⟩
    · exact Or.inl ⟨k,⟨a,(fixed k).symm.trans h⟩,rfl⟩
    exact Or.inr ⟨e,h⟩
  rintro (⟨k,⟨a,rfl⟩,rfl⟩ | ⟨e,h⟩)
  · exact ⟨Or.inl ⟨_,a,rfl⟩,fixed _⟩
  exact ⟨Or.inr e,h⟩

theorem even_at (locality : LocalTo g B) (a : Alt B) (r : Reg B t) (x : R) :
    (t.filter (fun i => g i = x)).card % 2 = 0 := by
  obtain ⟨b,y⟩ := r.matching a
  apply Paired.even (m := b)
  refine y.toPaired.restrict (filter_subset ..) ?_
  intro i hi; obtain ⟨e,v⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨y.mem e,(locality (y.edge e)).symm.trans v⟩

theorem same_place (locality : LocalTo g B) (fixed : ∀ i, g (m i) = g i)
    (a : Alt B) (p : Distinct m d) (u : Disjoint (spread m d) {i,j})
    (r : Reg B (spread m d ∪ {i,j})) : g i = g j := by
  by_contra n
  have e := even_at locality a r (g i)
  rw [filter_union,filter_insert,filter_singleton,if_pos rfl,if_neg (Ne.symm n),
    insert_empty_eq,card_union_of_disjoint] at e
  · rw [card_singleton,spread_at fixed] at e
    have v : Distinct m (d.filter (fun k => g k = g i)) :=
      Set.InjOn.mono (disjSum_mono (filter_subset ..) (filter_subset ..)) p
    have := v.even; omega
  exact u.mono (filter_subset ..) (by simp)

end

theorem Placed.separate (j₀ : Placed g f x)
    (pos : ∀ i j, g i ≠ g j → 0 < f (g i) (g j))
    (w : Surface P All x L) (a : Alt P.mat)
    (s : P.mate i = i) (z : P.mate j = j) (e : Equality P x.q {i,j}) : g i = g j := by
  have b : Singles P {i,j} := by intro k h; simp only [mem_insert,mem_singleton] at h; grind
  obtain ⟨d,p,r⟩ := (w.equality b a).mp e
  have y := (w.isolated_at b).disjoint p
  rw [image_id] at y
  exact same_place (j₀.price.localize pos) j₀.fixed (tight_alt (w.skew (Span.all V) a) _) p y r

end
end FastLDMI.Arbor
