import GMP.Four.Localize

/-!
# Two interlaced supports have one color

The two shared-witness inclusions go in opposite directions.
First the free-edge condition forces the anchor levels to agree.
The same inclusions then force the colors to agree.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem anchor_order (h : m.Sound) (prev : m.Below d)
    (a : (m.rep A).Duo r s) (b : (m.rep B).Duo x z)
    (p : m.parts (m.base A) none r s) (lt : m.base A < d)
    (ne : m.cuts.color A ≠ m.cuts.color B) (mid : m.T.Separates x r s) :
    m.base B ≤ m.base A := by
  by_contra! bad
  have e := (h.disjoint ne).flip
  obtain ⟨j,u,ok⟩ := pick h a (allows _)
  have read := u.covers h a prev lt p ok (e _ b.1 _ a.1) (e _ b.1 _ a.2.1) mid
    ((h.free b).le bad.le)
  exact (h.free b).missed j (u.level.trans_lt bad) read

theorem interlaced (h : m.Sound) (prev : m.Below d)
    (a : (m.rep A).Duo r s) (b : (m.rep B).Duo x z)
    (p : m.parts (m.base A) none r s) (q : m.parts (m.base B) none x z)
    (lt : m.base A < d) (lb : m.base B < d)
    (mid : m.T.Separates x r s) (inside : m.T.Separates r x z) :
    m.cuts.color A = m.cuts.color B := by
  by_contra ne
  have e := h.disjoint ne
  have eq := Nat.le_antisymm (anchor_order h prev b a q lb (Ne.symm ne) inside)
    (anchor_order h prev a b p lt ne mid)
  have ha := h.heads a.swap
  have hb := h.heads b
  rw [← eq] at hb
  apply ne
  apply ha.match_colors hb
  · intro j js jr
    have u : m.Shared A r s j := ⟨jr,js⟩
    exact ⟨u.level,u.covers h a prev lt p (allows _) (e.flip _ b.1 _ a.1) (e.flip _ b.1 _ a.2.1)
      mid (by rw [eq]; exact h.free b)⟩
  · intro j jx jz
    rw [eq] at jx jz ⊢
    have u : m.Shared B x z j := ⟨jx,jz⟩
    exact ⟨u.level,u.covers h b prev lb q (allows _) (e _ a.1 _ b.1) (e _ a.1 _ b.2.1)
      inside (by rw [← eq]; exact h.free a)⟩

theorem remove_exclusion (h : m.Sound) (prev : m.Below d) (a : (m.rep A).Duo r s)
    (lt : m.base A < d) (ne : m.cuts.color A ≠ c)
    (q : m.parts (m.base A) (some c) r s) : m.parts (m.base A) none r s := by
  by_contra bad
  obtain ⟨i,hi,w⟩ := first_of_apart bad
  apply ne
  apply color h a
  intro y g
  obtain ⟨p,k⟩ := prev y (g.level.trans_lt lt)
  have hit := k.located.color (g.pair h a) i (hi.trans_eq g.level.symm) w
  exact hit.symm.trans (w.mono hi q)

end Scene
end GMP.Four
