import GeneralMatching.Search.Road

/-! 祖先探索の出力条件。二本の道は共通の終点を除いて交わらない。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {p q r : Road}


theorem Trail.excludes (h : Trail B s i p a) (l : Forest B s) : a ∉ feet p := by
  intro hi
  obtain ⟨_,_,_,_,t,c⟩ := h.position hi
  rw [t.empty_of_cycle l] at c; contradiction

theorem Trail.once (h : Trail B s i p a) (l : Forest B s) :
    (points p).Nodup ∧ (mids p).Nodup := by
  induction h with
  | stop => exact ⟨List.nodup_nil,List.nodup_nil⟩
  | @step i j f e k p a w h ih =>
    have ni : i ∉ feet p := by
      intro hi
      obtain ⟨_,_,_,t,_⟩ := h.position hi
      have := (Trail.step w t).empty_of_cycle l; contradiction
    refine ⟨List.nodup_cons.mpr ⟨mt mem_feet.mpr ni,ih.1⟩,
      List.nodup_cons.mpr ⟨fun hj => ?_,ih.2⟩⟩
    obtain ⟨x,_,_,_,u,v,_⟩ := h.atSite (mem_sites.mpr hj)
    exact ni ((u.same w) ▸ v)

theorem Trail.cards (h : Trail B s i p a) (l : Forest B s) :
    (feet p).card = p.length ∧ (sites p).card = p.length := by
  rw [feet,sites,List.toFinset_card_of_nodup (h.once l).1,List.toFinset_card_of_nodup (h.once l).2]
  simp [points,mids]

theorem Trail.length (h : Trail B s i p a) (l : Forest B s) : p.length < B.R.card := by
  have hs : feet p ⊆ B.R := h.cover.trans (sdiff_subset.trans (filter_subset ..))
  rw [←(h.cards l).1]
  exact card_lt_card ⟨hs,fun u => h.excludes l (u (mem_light.mp h.endAt).1)⟩

theorem Trail.zone_sub (h : Trail B s i p a) : zone p ⊆ B.R :=
  union_subset (h.cover.trans (sdiff_subset.trans (filter_subset ..))) (h.under.trans (filter_subset ..))

theorem Trail.no_cross (h : Trail B s i p a) (t : Trail B s j q b) :
    Disjoint (feet p) (sites q) := disjoint.mono (h.cover.trans sdiff_subset) t.under

theorem Trail.size (h : Trail B s i p a) (l : Forest B s) : (zone p).card = 2*p.length := by
  rw [zone,card_union_of_disjoint (h.no_cross h),(h.cards l).1,(h.cards l).2,two_mul]

theorem Trail.hop_iff (h : Trail B s i p a) (w : Hop B s u j f e k) :
    u ∈ feet p ↔ j ∈ sites p := by
  constructor
  · intro hi
    obtain ⟨_,_,_,_,t,v,_⟩ := h.atFoot hi
    exact (t.unique w).1 ▸ v
  · intro hj
    obtain ⟨_,_,_,_,t,v,_⟩ := h.atSite hj
    exact t.same w ▸ v

theorem Trail.both (h : Trail B s i p a) (t : Trail B s j q b)
    (sep : Disjoint (feet p) (feet q)) : Disjoint (zone p) (zone q) := by
  have hm : Disjoint (sites p) (sites q) := by
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨_,_,_,_,x,w,_⟩ := h.atSite hj
    exact disjoint_left.mp sep w ((t.hop_iff x).mpr hk)
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sep,h.no_cross t⟩,
    disjoint_union_right.mpr ⟨(t.no_cross h).symm,hm⟩⟩

abbrev Result := (ℕ × Road) × ℕ × Road

structure Pivot (B : Board) (s : Paint) (i j a b : ℕ) (p q : Road) : Prop where
  left : Trail B s i p a
  right : Trail B s j q b
  sep : Disjoint (feet p) (feet q)
  apart : a ∉ feet q
  away : b ∉ feet p
  done : a = b ∨ (s a = start ∧ s b = start)

def Hit (B : Board) (s : Paint) (i j : ℕ) (z : Result) :=
  Pivot B s i j z.1.1 z.2.1 z.1.2 z.2.2

theorem Pivot.swap (h : Pivot B s i j a b p q) : Pivot B s j i b a q p :=
  ⟨h.right,h.left,h.sep.symm,h.away,h.apart,h.done.imp Eq.symm And.symm⟩

theorem Pivot.cross (h : Pivot B s i j a b p q) : Disjoint (zone p) (zone q) :=
  h.left.both h.right h.sep

theorem Pivot.size (h : Pivot B s i j a b p q) (l : Forest B s) :
    (zone p ∪ zone q).card = 2*(p.length+q.length) := by
  rw [card_union_of_disjoint h.cross,h.left.size l,h.right.size l,Nat.mul_add]

end
end GM.Search

