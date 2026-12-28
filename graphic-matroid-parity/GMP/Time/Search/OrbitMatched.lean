import GMP.Time.Search.OrbitGraph

/-!
# Matching the scalar mutual-minimum test with the abstract ledger
-/

namespace GMP.Search.Orbit

open Mini

variable {p : Line} {k : ℕ} {T : MergeTree} {f : Names}

namespace Table

def eligible (b : Table p k) (t i j : ℕ) :=
  b.edge i j ∧ p.born i ≤ t ∧ p.born j ≤ t ∧ ¬ p.atTime t i j

def less (b : Table p k) : Rel := fun i j => b.value i < b.value j
def matched (b : Table p k) (t : ℕ) := mutualR k (b.eligible t) b.less b.less
def sold (b : Table p k) (i j : ℕ) := ∃ t ≤ p.last, b.matched t i j

end Table

namespace Layout

variable (l : Layout p k T f) (b : Table p k) {t x y : ℕ}

theorem available (ht : t ≤ p.last) (hx : x < T.count) (hy : y < T.count) :
    (l.graph b).Eligible t x y ↔ b.eligible t (f x) (f y) := by
  simp only [LocalGraph.Eligible,graph,Table.eligible,hx,hy,true_and,
    l.label.connected l.valid hx hy ht]

theorem matched (ht : t ≤ p.last) (hx : x < T.count) (hy : y < T.count)
    (h : b.matched t (f x) (f y)) : (l.graph b).Mutual t x y := by
  have e := h.1.1.1
  refine ⟨(l.available b ht hx hy).mpr h.1.1,?_,?_⟩
  · intro j g
    have hj : j < T.count := g.1.2.1
    have a := (l.available b ht hx hj).mp g
    have u : b.value (f y) ≤ b.value (f j) :=
      le_of_not_gt (h.1.2 _ (b.size a.1).2 a)
    rcases u.eq_or_lt with r|r
    · exact le_of_eq (congrArg (l.graph b).lowKey (l.inj hy hj (b.low e a.1 r)))
    exact (serial_lt (v:=b.value ∘ f) hy hj r).le
  intro i g
  have hi : i < T.count := g.1.1
  have a := (l.available b ht hi hy).mp g
  have u : b.value (f x) ≤ b.value (f i) :=
    le_of_not_gt (h.2.2 _ (b.size a.1).1 a)
  rcases u.eq_or_lt with r|r
  · exact le_of_eq (congrArg (l.graph b).highKey (l.inj hx hi (b.high e a.1 r)))
  exact (serial_lt (v:=b.value ∘ f) hx hi r).le

theorem reserved (h : b.sold x y) :
    ∃ e ∈ (l.graph b).log (fun _ => True) p.last, f e.x = x ∧ f e.y = y := by
  obtain ⟨t,ht,m⟩ := h
  obtain ⟨a,d⟩ := b.size m.1.1.1
  obtain ⟨u,hu,rfl⟩ := l.onto a
  obtain ⟨v,hv,rfl⟩ := l.onto d
  obtain ⟨e,c,g,r,_⟩ :=
    (l.matched b ht hu hv m).reserved (check:=fun _ => True) (l.bounded b) trivial ht
  exact ⟨e,c,congrArg f g,congrArg f r⟩

end Layout

end GMP.Search.Orbit

