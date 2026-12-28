import GMP.Time.Search.OrbitFuse

/-!
# A binary union tree for every finite prefix of the calendar
-/

namespace GMP.Search.Orbit

open Mini

variable {p : Line} {s : SetOf} {T : MergeTree} {f : Names}

theorem Line.singleton (p : Line) (x : ℕ) : Built p {x} .leaf := by
  refine ⟨trivial,by simp [MergeTree.count],fun _ _ _ => Nat.zero_le _,?_⟩
  intro o
  refine ⟨fun _ => x,⟨by simp,?_,?_⟩,by simp [MergeTree.cells],by simp [MergeTree.cells]⟩
  · intro u h
    have eq := Finset.mem_singleton.mp h
    exact ⟨o,by simp [span,MergeTree.count],eq.symm⟩
  intro i j hi hj _
  simp only [span,MergeTree.count] at hi hj
  omega

theorem Line.build (p : Line) (s : SetOf) (h : s.Nonempty) : ∃ T, Built p s T := by
  by_cases small : s.card = 1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp small
    subst s
    exact ⟨_,p.singleton x⟩
  obtain ⟨a,b,t,c⟩ := p.cut (s:=s) (by have := Finset.card_pos.mpr h; omega)
  have w := c.sum
  have ha := Finset.card_pos.mpr c.left
  have hb := Finset.card_pos.mpr c.right
  obtain ⟨L,u⟩ := p.build a c.left
  obtain ⟨R,v⟩ := p.build b c.right
  rcases le_total R.count L.count with q|q
  · exact u.join v c q
  exact v.join u c.swap q
termination_by s.card
decreasing_by all_goals omega

theorem Label.connected (v : Label p s T 0 f) (valid : T.Valid)
    {i j t : ℕ} (hi : i < T.count) (hj : j < T.count) (ht : t ≤ p.last) :
    T.Connected t i j ↔ p.atTime t (f i) (f j) := by
  by_cases e : i = j
  · subst j
    exact ⟨fun _ => (p.equiv t ht).refl _,fun _ => .inl rfl⟩
  obtain ⟨z,hz,c⟩ := MergeTree.cross_exists (T:=T) (a:=0) (x:=i) (y:=j)
    (by omega) (by omega) e
  exact (MergeTree.connected_iff valid hz c t).trans (v.when _ hz _ _ c t ht).symm

end GMP.Search.Orbit

