import GMP.Time.Search.OrbitCut

/-!
# Dates of the actual and completing joins
-/

namespace GMP.Search.Orbit

open Mini

structure Date (p : Line) (s a b : SetOf) (dt : ℕ) : Prop where
  touch : ∀ {i j}, i ∈ a → j ∈ b → ∀ t ≤ p.last, p.atTime t i j ↔ dt ≤ t
  mature : ∀ i ∈ s, p.born i ≤ dt
  first : ∀ t ≤ p.last, p.full t s → dt ≤ t

def Early (p : Line) (s : SetOf) (T : MergeTree) :=
  ∀ t ≤ p.last, p.full t s → T.last ≤ t

variable {p : Line} {s a b : SetOf} {t : ℕ} {L R : MergeTree}

theorem Cut.date (c : Cut p s a b t) (u : Early p a L) (v : Early p b R) :
    ∃ dt, Date p s a b dt ∧ L.last < dt ∧ R.last < dt := by
  have per : ∀ i ∈ a, ∀ j ∈ b, ∀ q ≤ p.last, p.atTime q i j ↔ t+1 ≤ q := by
    intro i hi j hj q hq
    constructor
    · intro d
      by_contra! n
      exact c.separate hi hj (p.mono (Nat.le_of_lt_succ n) c.time _ _ d)
    intro e
    exact p.mono e hq _ _ (c.after (e.trans hq) _ (c.mem_left hi) _ (c.swap.mem_left hj))
  have min : ∀ q ≤ p.last, p.full q s → t+1 ≤ q := by
    obtain ⟨i,hi⟩ := c.left
    obtain ⟨j,hj⟩ := c.right
    exact fun q hq f => (per _ hi _ hj q hq).mp (f _ (c.mem_left hi) _ (c.swap.mem_left hj))
  by_cases h : t < p.last
  · obtain ⟨l,r⟩ := c.before h
    refine ⟨t+1,⟨fun hi hj => per _ hi _ hj,?_,min⟩,
      Nat.lt_succ_of_le (u _ h.le l),Nat.lt_succ_of_le (v _ h.le r)⟩
    intro i hi
    have j : ∃ j ∈ s, i ≠ j := by
      obtain ⟨x,hx⟩ := c.left
      obtain ⟨y,hy⟩ := c.right
      by_cases q : i = x
      · subst i
        exact ⟨y,c.swap.mem_left hy,fun z => Finset.disjoint_left.mp c.disjoint hx (z.symm ▸ hy)⟩
      exact ⟨x,c.mem_left hx,q⟩
    obtain ⟨j,hj,n⟩ := j
    exact p.active _ h _ _ (c.after h _ hi _ hj) n
  refine ⟨p.last+1+L.last+R.last,⟨?_,fun i _ => (p.cap i).trans (by omega),?_⟩,by omega,by omega⟩
  · intro i j hi hj q hq
    rw [per _ hi _ hj _ hq]; omega
  intro q hq f
  have := min _ hq f
  omega

end GMP.Search.Orbit

