import GMP.Time.Search.OrbitAccount

/-!
# Old reservations keep their witnesses across arbitrary insertions
-/

namespace GMP.Search.Orbit

open Mini

open Mini.Local

variable {b c : System} {p q : Line} {R I S : Rel} {i j t : ℕ}

namespace Account

variable (a : Account b R I p) (v : Advance b c) (d : p.Next S (liveSlot c) q)
include a v d

theorem earlier (u : t ≤ p.last) :
    eligible c q t i j ↔ eligible b p t i j := by
  unfold eligible
  rw [d.born u,d.born u,d.2.2.1 _ u]
  constructor
  · rintro ⟨g,x,y,w⟩
    have h := v.edge i j ((a.awake _).mp (x.trans u)) ((a.awake _).mp (y.trans u))
    exact ⟨h.mpr g,x,y,w⟩
  exact fun h => ⟨v.included h.1,h.2⟩

theorem retained (h : Issued b p i j) : Issued c q i j := by
  obtain ⟨n,w,u⟩ := h
  have E := u.1.1.1
  have e := (a.earlier v d w).mpr u.1.1
  refine ⟨n,w.trans (by rw [d.1]; omega),⟨e,?_⟩,e,?_⟩
  · intro y hy s f
    have old := (a.earlier v d w).mp s
    apply u.1.2 _ (v.size ▸ hy) old
    unfold prior
    rw [v.stable y (.inr old.1.2.1),v.stable j (.inr E.2.1)]
    exact f
  intro x hx s f
  have old := (a.earlier v d w).mp s
  apply u.2.2 _ (v.size ▸ hx) old
  unfold prior
  rw [v.stable x (.inl old.1.1),v.stable i (.inl E.1)]
  exact f

theorem next (g : Good c) : Account c S I q := by
  refine ⟨g,d.2.1,d.2.2.2.2.2,?_,fun i j h => a.retained v d (a.history i j h)⟩
  intro x y hx hy m
  have u : p.awake x := by
    by_contra n
    have z := d.2.2.2.2.1 x n
    have r : q.born y ≤ q.last := (d.2.2.2.2.2 y).mpr (.inr hy)
    rw [d.1] at r
    omega
  have low : b.low x := ((a.awake _).mp u).resolve_left (fun o => g.disjoint _ (v.high _ o) hx)
  by_cases l : b.low y
  · have w := (a.awake _).mpr (.inr l)
    rw [d.2.2.2.1 x u,d.2.2.2.1 y w] at m
    rw [← v.stable x (.inr low),← v.stable y (.inr l)]
    exact a.sorted x y low l m
  exact v.last _ _ low hy l

end Account

end GMP.Search.Orbit

