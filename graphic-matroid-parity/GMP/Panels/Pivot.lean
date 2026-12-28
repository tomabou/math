import GMP.Panels.Cert

/-!
# Transport of delayed certificates through a Schur pivot

The two impact labels specify which lower colors a pair of pivot rows can
touch. A pivot row can be a pending row, a linear combination from a single
color, or the common outgoing row of twins of different colors. The last
case has no impact label. The proof uses the actual binary row operations.
-/

namespace GMP.Panels

open UMP.Root UMP.Root.UnitStep UMP.Profile Finset

variable {R J X K : Type} [Field K] {A : Table R J} {s t : Front R} {u : Front J}
    {x y D : R} {E F : Option R} {i j : J}

/-- An E certificate is preserved at this row. An S certificate can have
a nonzero pivot entry only when this row hits its recorded lower color. -/
structure Impact (A : Table R J) (s : Front R) (x : R) (E : Option R) : Prop where
  equal : ∀ i j, s.Agree (A i) (A j) → A i x = A j x
  support : ∀ i D, s.On (A i) D → A i x ≠ 0 → E = some D

theorem Impact.ordinary (A : Table R J) (hx : s.keep x = true) :
    Impact A s x (some (s.tint x)) :=
  ⟨fun _ _ h => h x hx, fun _ _ h ne => congrArg some (h x hx ne)⟩

/-- Lower exits after realization, including a possible zero-copy summand. -/
theorem Impact.combination (U : Finset R) (k : R → Bit)
    (kept : ∀ a ∈ U, s.keep a = true) (same : ∀ a ∈ U, s.tint a = D)
    (mix : ∀ i, A i x = ∑ a ∈ U, k a * A i a) :
    Impact A s x (some D) := by
  constructor
  · intro i j h
    rw [mix i,mix j]
    exact sum_congr rfl fun a ha => by rw [h a (kept a ha)]
  · intro i C hc nz
    by_contra ne
    apply nz
    rw [mix i]
    refine sum_eq_zero fun a ha => ?_
    have zero : A i a = 0 := by
      by_contra bad
      exact ne (congrArg some ((same a ha).symm.trans (hc a (kept a ha) bad)))
    rw [zero,mul_zero]

/-- Higher exits with a single pending twin color. -/
theorem Impact.twin (hy : s.keep y = true) (eq : ∀ i, A i x = A i y) :
    Impact A s x (some (s.tint y)) := by
  refine ⟨fun i j h => (eq i).trans ((h y hy).trans (eq j).symm),?_⟩
  exact fun i _ h ne => congrArg some (h _ hy (by rwa [← eq i]))

/-- Higher exits with two differently colored twins. Every S certificate
then vanishes at the actual pivot row. -/
theorem Impact.twins {a b : R} (ha : s.keep a = true) (hb : s.keep b = true)
    (diff : s.tint a ≠ s.tint b)
    (ea : ∀ i, A i x = A i a) (eb : ∀ i, A i x = A i b) :
    Impact A s x none := by
  refine ⟨fun i j h => (ea i).trans ((h a ha).trans (ea j).symm),?_⟩
  intro i C h ne
  have ca := h a ha (by rwa [← ea i])
  have cb := h b hb (by rwa [← eb i])
  exact (diff (ca.trans cb.symm)).elim

variable {p : Pivot R Bit}

/-- Transport conditions at one rectangle. Lower colors are read before
any deletions. At most one pivot acts on any single S certificate. -/
structure Change (p : Pivot R Bit) (A : Table R J) (s t : Front R) (E F : Option R) : Prop where
  left : Impact A s p.e E
  right : Impact A s p.f F
  separate : ∀ D, E = some D → F ≠ some D
  smaller : s.Refines t
  goneL : ∀ a, t.keep a = true → E ≠ some (s.tint a)
  goneR : ∀ a, t.keep a = true → F ≠ some (s.tint a)

def update (p : Pivot R Bit) (A : Table R J) : Table R J := fun i => p.update (A i)

theorem Change.agree (h : Change p A s t E F) (eq : s.Agree (A i) (A j)) :
    t.Agree (update p A i) (update p A j) := by
  intro a ha
  simp only [update,Pivot.update,eq a (h.smaller.kept a ha),h.left.equal i j eq,
    h.right.equal i j eq]

private theorem untouched (h : Impact A s x E) (onD : s.On (A i) D) (ne : E ≠ some D) :
    A i x = 0 := by
  by_contra nz
  exact ne (h.support i D onD nz)

theorem Change.left_hit (h : Change p A s t E F) (onD : s.On (A i) D)
    (hit : E = some D) (a : R) (ha : t.keep a = true) :
    update p A i a = -p.left a * A i p.e := by
  have zero : A i a = 0 := by
    by_contra nz
    exact h.goneL a ha (hit.trans (congrArg some (onD a (h.smaller.kept a ha) nz)).symm)
  have off := untouched h.right onD (h.separate D hit)
  simp [update,Pivot.update,zero,off]

theorem Change.right_hit (h : Change p A s t E F) (onD : s.On (A i) D)
    (hit : F = some D) (a : R) (ha : t.keep a = true) :
    update p A i a = -p.right a * A i p.f := by
  have zero : A i a = 0 := by
    by_contra nz
    exact h.goneR a ha (hit.trans (congrArg some (onD a (h.smaller.kept a ha) nz)).symm)
  have off := untouched h.left onD (fun e => h.separate D e hit)
  simp [update,Pivot.update,zero,off]

theorem Change.both_miss (h : Change p A s t E F) (onD : s.On (A i) D)
    (hL : E ≠ some D) (hR : F ≠ some D) :
    update p A i = A i := by
  funext a
  simp [update,Pivot.update,untouched h.left onD hL,untouched h.right onD hR]


/-- A zero column has support in every color, so it also vanishes at an
effective pivot row. A valid pivot supplies two distinct indices. -/
theorem Impact.zero (h : Impact A s x E) (p : Pivot R Bit) (z : s.Empty (A i)) :
    A i x = 0 := by
  by_contra ne
  have all (D : R) : s.On (A i) D := fun a ha nz => (nz (z a ha)).elim
  have eq := Option.some.inj ((h.support i _ (all p.e) ne).symm.trans (h.support i _ (all p.f) ne))
  exact p.ok (by rw [eq])

theorem Change.origins (h : Change p A s t E F) (hit : t.Hit (update p A i)) :
    s.Hit (A i) := by
  by_contra no
  have empty : s.Empty (A i) := fun a ha => Classical.byContradiction (fun ne => no ⟨a,ha,ne⟩)
  obtain ⟨a,ha,nz⟩ := hit
  exact nz (by simp [update,Pivot.update,h.left.zero p empty,h.right.zero p empty,
    empty a (h.smaller.kept a ha)])

private theorem bit_one : ∀ b : Bit, b ≠ 0 → b = 1 := by decide

/-- At a touched S color every numerically nonzero surviving column
becomes the same pivot multiplier. There is no work proportional to the
size of the color and no test of the support reference. -/
theorem Related.pivot (rel : Related s (A i) (A j)) (h : Change p A s t E F)
    (hi : t.Hit (update p A i)) (hj : t.Hit (update p A j)) :
    Related t (update p A i) (update p A j) := by
  rcases rel with same | ⟨D,ci,cj⟩
  · exact .inl (h.agree same)
  by_cases left : E = some D
  · have val {a : J} (c : s.On (A a) D) (nonzero : t.Hit (update p A a)) :
        A a p.e = 1 := by
      obtain ⟨x,hx,nz⟩ := nonzero
      apply bit_one
      intro z
      exact nz (by rw [h.left_hit c left x hx,z,mul_zero])
    left
    intro x hx
    rw [h.left_hit ci left x hx,h.left_hit cj left x hx,val ci hi,val cj hj]
  by_cases right : F = some D
  · have val {a : J} (c : s.On (A a) D) (nonzero : t.Hit (update p A a)) :
        A a p.f = 1 := by
      obtain ⟨x,hx,nz⟩ := nonzero
      apply bit_one
      intro z
      exact nz (by rw [h.right_hit c right x hx,z,mul_zero])
    left
    intro x hx
    rw [h.right_hit ci right x hx,h.right_hit cj right x hx,val ci hi,val cj hj]
  rw [h.both_miss ci left right,h.both_miss cj left right]
  exact Related.lower (.inr ⟨D,ci,cj⟩) h.smaller

theorem Certified.pivot (cert : Certified A s u) (h : Change p A s t E F) :
    Certified (update p A) t u := by
  intro i j hi hj eq ci cj
  exact (cert _ _ hi hj eq (h.origins ci) (h.origins cj)).pivot h ci cj

theorem Good.pivot [Fintype R] {σ : Bit →+* K} {v w : R → X → K}
    (old : Good σ v A s u) (h : Change p A s t E F) (valid : t.Valid w)
    (step : Progress v w p.e p.f) :
    Good σ w (update p A) t u := by
  refine ⟨valid,?_,old.cert.pivot h⟩
  intro i live
  apply old.live
  intro dead
  have gone := Progress.dead (p := p.map σ) step dead
  rw [Pivot.map_update] at gone
  exact live gone

end GMP.Panels
