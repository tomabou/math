import FastLDMI.HI.Seam

/-!
# Stability of the ordered reserve under deletion

Pivoting one pair preserves the full upper triangular zero region
and the diagonal of the tip-by-bud table. In addition, all earlier
tip rows are unchanged, including the two deleted columns.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] {A : Mat (V T I R) K} {w : Finset R} {time : R → ℕ} {i j k : R}

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem tip_ne_tip (n : i ≠ j) :
    tip (T := T) (I := I) i ≠ tip j := by simp [tip,n]

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem bud_ne_bud (n : i ≠ j) :
    bud (T := T) (I := I) i ≠ bud j := by simp [bud,n]

namespace Reserve
variable (h : Reserve A w time) (a : Alt A)
include h a

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem tips (mi : i ∈ w) (mk : k ∈ w) : A (tip i) (tip k) = 0 := by
  rcases lt_trichotomy (time i) (time k) with l|q|g
  · exact (h.later i mi k mk l).2
  · have eq : i = k := h.ordered mi mk q
    subst k; exact a.diag _
  rw [a.skew,(h.later k mk i mi g).2,neg_zero]

variable (mj : j ∈ w)
include mj

theorem still (mi : i ∈ w.erase j) (mk : k ∈ w.erase j) (le : time i ≤ time k) :
    HI.strip A (bud j) (tip j) (tip i) (bud k) = A (tip i) (bud k) := by
  obtain ⟨ij,ii⟩ := mem_erase.mp mi
  obtain ⟨kj,kk⟩ := mem_erase.mp mk
  apply strip.fixed a ⟨(bud_ne_tip _ _).symm,tip_ne_tip ij⟩ ⟨bud_ne_bud kj,bud_ne_tip _ _⟩
    (.inl (h.tips a mj ii))
  rcases lt_or_ge (time i) (time j) with l|g
  · left
    rw [a.skew,(h.later i ii j mj l).1,neg_zero]
  exact .inr (h.later j mj k kk (lt_of_le_of_ne (g.trans le)
    (fun e => kj (h.ordered kk mj e.symm)))).1

theorem older (mi : i ∈ w) (lt : time i < time j) (y : V T I R) :
    HI.strip A (bud j) (tip j) (tip i) y = A (tip i) y := by
  obtain ⟨l,r⟩ := h.later i mi j mj lt
  by_cases n : survives (bud j) (tip j) y
  · apply strip.fixed a ⟨(bud_ne_tip _ _).symm,tip_ne_tip (ne_of_apply_ne time lt.ne)⟩ n
      (.inl (h.tips a mj mi))
    exact .inl (by rw [a.skew,l,neg_zero])
  rw [HI.strip,if_neg (fun p => n p.2)]
  simp only [survives,not_and_or,not_not] at n
  rcases n with rfl|rfl
  · exact l.symm
  exact r.symm

theorem peel : Reserve (HI.strip A (bud j) (tip j)) (w.erase j) time := by
  refine ⟨fun _ m _ n => h.ordered (mem_of_mem_erase m) (mem_of_mem_erase n),?_,?_⟩
  · intro i mi
    rw [Edge,h.still a mj mi mi le_rfl]
    exact h.contact _ (mem_of_mem_erase mi)
  intro i mi k mk lt
  obtain ⟨ij,ii⟩ := mem_erase.mp mi
  obtain ⟨kj,kk⟩ := mem_erase.mp mk
  refine ⟨(h.still a mj mi mk lt.le).trans (h.later _ ii _ kk lt).1,?_⟩
  exact (strip.fixed a ⟨(bud_ne_tip _ _).symm,tip_ne_tip ij⟩
    ⟨(bud_ne_tip _ _).symm,tip_ne_tip kj⟩ (.inl (h.tips a mj ii)) (.inr (h.tips a mj kk))).trans
    (h.tips a ii kk)

end Reserve
end FastLDMI.HI
