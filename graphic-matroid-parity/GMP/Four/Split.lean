import GMP.Four.Quad

/-!
# Distinguishing a pairing by a two-against-two cut
-/

namespace GMP.Four

variable {V E : Type} {x y z r s t : E} {u v w : V} {Q : V → Prop}
variable {T : Tree V E}

namespace Quad

variable {q : Quad V} {f g : V → Bool} {p p' : Pattern} {i j : Bool}

theorem varies_iff (q : Quad V) (f : V → Bool) : Varies f q.region ↔
    ¬ (f q.a = f q.b ∧ f q.a = f q.c ∧ f q.a = f q.d) := by
  constructor
  · rintro ⟨u,hu,v,hv,h⟩ e
    unfold region at hu hv
    unfold Path at h
    grind
  · intro h
    by_contra bad
    have e (v) (p : q.region v) : f q.a = f v := by
      by_contra ne
      exact bad ⟨q.a,.inl rfl,v,p,ne⟩
    exact h ⟨e _ (.inr (.inl rfl)),e _ (.inr (.inr (.inl rfl))),e _ (.inr (.inr (.inr rfl)))⟩

theorem Split.equal (h : q.Split f p) (i : Bool) :
    f ((q.perm p).start i) = f ((q.perm p).stop i) := not_ne_iff.mp (h.2 i)

theorem Split.diff (h : q.Split f p) :
    f ((q.perm p).start false) ≠ f ((q.perm p).start true) := by
  have a := h.1
  rw [← perm_region q p,varies_iff] at a
  exact fun eq => a ⟨h.equal false,eq,eq.trans (h.equal true)⟩

theorem Split.even (h : q.Split f p) : ¬ q.Touch f := by
  rw [← perm_touch q p]
  exact fun e => ((q.perm p).touch f).mp e (iff_of_false (h.2 _) (h.2 _))

theorem Split.unique (h : q.Split f p) (k : q.Split f p') : p = p' := by
  have d := h.diff
  have m := h.equal false
  have n := h.equal true
  have i := k.equal false
  have j := k.equal true
  cases p <;> cases p' <;> simp only [perm,start,stop,Bool.false_eq_true,↓reduceIte]
    at d m n i j ⊢ <;> grind

theorem Both.choose (h : q.Both f) : ∃ p, q.Split f p := by
  have a : f q.a ≠ f q.b := h false
  have b : f q.c ≠ f q.d := h true
  rcases two (c := f q.a) b with l|l
  · refine ⟨.across,(h false).varies,?_⟩
    intro i
    cases i
    · exact fun k => k l
    · exact fun k => k (same a.symm (show f q.d ≠ f q.a by rw [l]; exact b.symm))
  · refine ⟨.reverse,(h false).varies,?_⟩
    intro i
    cases i
    · exact fun k => k l
    · exact fun k => k (same a.symm (show f q.c ≠ f q.a by rw [l]; exact b))

theorem even_choice (h : Varies f q.region) (k : ¬ q.Touch f) : ∃ p, q.Split f p := by
  by_cases e : ∃ i, q.hit i f
  · obtain ⟨i,s⟩ := e
    exact (joined k s).choose
  · exact ⟨.base,h,fun i hi => e ⟨i,hi⟩⟩

theorem Split.other (h : q.Split f p) (ne : p' ≠ p) : (q.perm p').Both f := by
  by_cases e : ∃ i, (q.perm p').hit i f
  · obtain ⟨i,k⟩ := e
    exact joined (mt (perm_touch _ _ _).mp h.even) k
  · exact (ne (Split.unique ⟨h.1,fun i hi => e ⟨i,hi⟩⟩ h)).elim

theorem Split.cross (h : q.Split f p) (k : (q.perm p).Both g) : Cross q.region f g := by
  intro a b
  have pick : ∃ i, f ((q.perm p).start i) ≠ a := by
    by_contra! bad
    exact h.diff ((bad false).trans (bad true).symm)
  obtain ⟨i,hi⟩ := pick
  rw [← perm_region q p]
  by_cases eq : g ((q.perm p).start i) = b
  · exact ⟨_,(q.perm p).stop_in i,(h.equal i) ▸ hi,fun l => k i (eq.trans l.symm)⟩
  · exact ⟨_,(q.perm p).start_in i,hi,eq⟩

theorem Split.cross_of_ne (h : q.Split f p) (k : q.Split g p') (ne : p ≠ p') :
    Cross q.region f g := h.cross (k.other ne)

end Quad
end GMP.Four
