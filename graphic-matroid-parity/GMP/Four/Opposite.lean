import GMP.Four.Interlace

/-!
# Crossing tree positions whose anchors precede the first split
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

structure EarlyCut (m : Scene V E U Y C) (d : ℕ) (A : U) : Prop where
  level : m.cuts.level A + d ≤ m.length
  anchor : ∀ {x z}, (m.rep A).Duo x z → m.base A < d

theorem earlyCut (h : m.Sound) (lt : d ≤ m.k) (lv : m.cuts.level A = d) :
    m.EarlyCut d A := by
  refine ⟨?_,fun a => (h.lower a).trans_eq lv⟩
  unfold length
  omega

theorem Accurate.part (a : m.Accurate y p) (h : m.Sound) (le : i ≤ m.k)
    (b : Bool) :
    m.Same i (some (m.low.color y)) ((m.aux y p).start b) ((m.aux y p).stop b) := by
  intro D lt e
  have ne : m.cuts.color D ≠ m.low.color y := fun eq => e (congrArg some eq.symm)
  have := h.range y
  exact a.below h (by unfold length; omega) ne

theorem path_parts (h : m.Sound) (prev : m.Below d)
    (a : (m.rep A).Duo r s) (lt : m.base A < d) (le : d ≤ m.k)
    (ne : m.cuts.color A ≠ m.low.color y)
    {j : Bool} (k : m.Accurate y p) (u : (m.aux y p).hit j (m.T.side r))
    (v : (m.aux y p).hit j (m.T.side s)) : m.parts (m.base A) none r s := by
  have local' : m.Local (m.base A) := localize h (prev.le lt.le)
  have ends := k.part h (lt.le.trans le) j
  have f := local' ends u (h.free a)
  have g := local' ends v (h.free a.swap)
  exact remove_exclusion h prev a lt ne (f.symm.trans g)

theorem opposite (h : m.Sound) (prev : m.Below d) (le : d ≤ m.k)
    (low : m.Quiet Q d) (ca : m.EarlyCut d A) (cb : m.EarlyCut d B)
    (across : Support.Across (m.rep A) (m.rep B) m.T Q) :
    m.cuts.color A = m.cuts.color B := by
  by_contra ne
  have dis := h.disjoint ne
  obtain ⟨x,z,b,ix,iz,odd⟩ := across
  obtain ⟨r,ar,_,mid⟩ := Support.across_pair dis b odd ix iz
  have lb := cb.anchor b
  have q : m.parts (m.base B) none x z := low.ends h prev b lb ix iz
  obtain ⟨y,j,ok⟩ := pick h b (allowed (Ne.symm ne))
  have diff : m.cuts.color A ≠ m.low.color y := fun e => ok (congrArg some e)
  obtain ⟨p,pf,i,u,v,path⟩ := j.through h b prev lb q (allows _)
    (dis _ ar _ b.1) (dis _ ar _ b.2.1) mid
  have length := (Nat.add_lt_add_left (j.level.trans_lt lb) (m.cuts.level A)).trans_le ca.level
  have even := pf.accurate.below (a := i) h length diff
  obtain ⟨s,a,more⟩ := Support.even (h.valid A) ar path even
  have la := ca.anchor a
  have pair := path_parts h prev a la le diff pf.accurate path more
  have other : m.T.side s (m.T.loc x) = m.T.side s (m.T.loc z) := by
    by_contra bad
    apply odd
    rw [a.bit,a.bit]
    exact xor_ne mid bad
  apply ne
  rcases Tree.extend more u v (dis _ ar _ b.1) (dis _ ar _ b.2.1)
      (dis _ a.2.1 _ b.1) (dis _ a.2.1 _ b.2.1) mid other with e|e
  · exact interlaced h prev a b pair q la lb e mid
  exact interlaced h prev a b.swap pair (Same.symm q) la lb e mid.symm

theorem crossing (h : m.Sound) (prev : m.Below d) (le : d ≤ m.k)
    (low : m.Quiet Q d) (ca : m.EarlyCut d A) (cb : m.EarlyCut d B)
    (cross : Cross Q (m.value A) (m.value B)) :
    m.cuts.color A = m.cuts.color B := by
  by_contra ne
  apply ne
  rcases Support.crossing (h.disjoint ne) cross with a|a
  · exact opposite h prev le low ca cb a
  exact (opposite h prev le low cb ca a).symm

end Scene
end GMP.Four
