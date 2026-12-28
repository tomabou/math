import GMP.Panels.Pivot

/-!
# Transporting true liveness and the numerical color registry together

An impact on a color is sound when its pivot direction lies on that line
and the line contains a live witness. First prove this also for a linear
combination of old formal directions. Then describe the concrete post-pivot
registry for ordinary, individually indexed copies.
-/

namespace GMP.Panels

open UMP.Root UMP.Root.UnitStep UMP.Profile Finset

variable {R J X K : Type} [Field K] {A : Table R J} {s t : Front R} {u : Front J}
    {x y D : R} {E F : Option R} {i j : J} {v w : R → X → K}

/-- A live witness is required to transport equality of directions. -/
structure Represents (s : Front R) (v : R → X → K) (x : R) (E : Option R) : Prop where
  witness : ∀ D, E = some D → ∃ a, s.keep a = true ∧ s.tint a = D ∧ v a ≠ 0
  line : ∀ D, E = some D → ∀ a, s.keep a = true → s.tint a = D → Parallel (v x) (v a)

theorem Represents.none (s : Front R) (v : R → X → K) (x : R) :
    Represents s v x none :=
  ⟨by simp,by simp⟩

theorem Represents.ordinary (h : s.Valid v) (hx : v x ≠ 0) :
    Represents s v x (some (s.tint x)) := by
  have k := h.live x hx
  constructor
  · rintro D e
    exact ⟨x,k,Option.some.inj e,hx⟩
  · intro D e a ha ea
    exact h.parallel x a k ha ((Option.some.inj e).trans ea.symm)

/-- The common input at a lower exit and the affine expansion at a higher
exit are both covered by the same linearity argument. -/
theorem Represents.combination (h : s.Valid v) (hx : v x ≠ 0)
    (U : Finset R) (k : R → K) (kept : ∀ a ∈ U, s.keep a = true)
    (same : ∀ a ∈ U, s.tint a = D) (mix : v x = ∑ a ∈ U, k a • v a) :
    Represents s v x (some D) := by
  constructor
  · intro C e
    by_contra hn
    apply hx
    rw [mix]
    refine sum_eq_zero fun a ha => ?_
    have z : v a = 0 := by
      by_contra nz
      exact hn ⟨a,kept a ha,(same a ha).trans (Option.some.inj e),nz⟩
    rw [z,smul_zero]
  · intro C e a ha ea i j
    rw [mix,Finset.sum_apply,Finset.sum_apply,sum_mul,sum_mul]
    refine sum_congr rfl fun b hb => ?_
    have eq := h.parallel b a (kept b hb) ha
      ((same b hb).trans ((Option.some.inj e).trans ea.symm))
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,eq i j]

theorem Represents.separate (l : Represents s v x E) (r : Represents s v y F)
    (ind : Independent (v x) (v y)) : ∀ D, E = some D → F ≠ some D := by
  intro C hl hr
  obtain ⟨a,ha,ea,nz⟩ := l.witness C hl
  exact (independent_iff _ _).mp ind
    ((l.line C hl a ha ea).trans_live (r.line C hr a ha ea).symm nz)

namespace Front

variable [DecidableEq R]

def clear (s : Front R) (E F : Option R) : Front R :=
  ⟨fun a => if E = some (s.tint a) ∨ F = some (s.tint a) then false else s.keep a,
   s.tint⟩

theorem clear_iff {a : R} : (s.clear E F).keep a = true ↔
    s.keep a = true ∧ E ≠ some (s.tint a) ∧ F ≠ some (s.tint a) := by
  simp only [clear]
  split <;> grind

theorem clear_refines (s : Front R) (E F : Option R) : s.Refines (s.clear E F) :=
  ⟨fun _ h => (clear_iff.mp h).1,fun _ _ h => h⟩

theorem survives (h : s.Valid v) (p : Progress v w x y)
    (l : Represents s v x E) (r : Represents s v y F)
    {a : R} (ha : w a ≠ 0) : (s.clear E F).keep a = true := by
  have keep := h.live a (p.live a ha)
  refine clear_iff.mpr ⟨keep,?_,?_⟩
  · intro eq
    exact (independent_iff _ _).mp (p.left a ha) (l.line _ eq _ keep rfl).symm
  · intro eq
    exact (independent_iff _ _).mp (p.right a ha) (r.line _ eq _ keep rfl).symm

theorem Valid.clear (h : s.Valid v) (p : Progress v w x y)
    (l : Represents s v x E) (r : Represents s v y F) :
    (s.clear E F).Valid w := by
  refine ⟨fun _ => survives h p l r,?_⟩
  intro a b ha hb eq
  by_contra bad
  have old := p.ties a b ((independent_iff _ _).mpr bad)
  exact (independent_iff _ _).mp old
    (h.parallel _ _ (clear_iff.mp ha).1 (clear_iff.mp hb).1 eq)

end Front

theorem Change.of_impact [DecidableEq R] {p : Pivot R Bit}
    (left : Impact A s p.e E) (right : Impact A s p.f F)
    (l : Represents s v p.e E) (r : Represents s v p.f F)
    (picked : Independent (v p.e) (v p.f)) :
    Change p A s (s.clear E F) E F :=
  ⟨left,right,l.separate r picked,s.clear_refines E F,
    fun _ h => (Front.clear_iff.mp h).2.1,fun _ h => (Front.clear_iff.mp h).2.2⟩

/-- An upper registry after pivoting. Extra permanent deletions are allowed. -/
structure Removed (s t : Front R) (x y : R) : Prop where
  thin : ∀ a, t.keep a = true → s.keep a = true
  colors : t.tint = s.tint
  left : ∀ a, t.keep a = true → s.tint a ≠ s.tint x
  right : ∀ a, t.keep a = true → s.tint a ≠ s.tint y

theorem Removed.refines (h : Removed s t x y) : s.Refines t :=
  ⟨h.thin,fun a b e => by rwa [h.colors]⟩

theorem Removed.mass_le [DecidableEq R] [Fintype R] (h : Removed s t x y) :
    t.mass ≤ s.mass := by
  unfold Front.mass
  rw [h.colors]
  apply Nat.add_le_add_right
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,h.thin a (mem_filter.mp ha).2⟩

theorem Removed.change {p : Pivot R Bit} (h : Removed s t p.e p.f)
    (req : s.Request p.e p.f) (A : Table R J) :
    Change p A s t (some (s.tint p.e)) (some (s.tint p.f)) := by
  refine ⟨.ordinary A req.1,.ordinary A req.2.1,?_,h.refines,?_,?_⟩
  · exact fun _ a b => req.2.2 ((Option.some.inj a).trans (Option.some.inj b).symm)
  · exact fun a ha e => h.left a ha (Option.some.inj e).symm
  · exact fun a ha e => h.right a ha (Option.some.inj e).symm

section Commit

variable [DecidableEq J]

/-- Commit an ordinary indexed pair and clear its certified colors. -/
def post (u : Front J) (i j : J) : Front J :=
  u.clear (some (u.tint i)) (some (u.tint j))

variable {p : Pivot R Bit}

theorem removed_post (u : Front J)
    (i j : J) : Removed u (post u i j) i j := by
  refine ⟨?_,rfl,?_,?_⟩
  · intro a ha
    exact (Front.clear_iff.mp ha).1
  · intro a ha e
    exact (Front.clear_iff.mp ha).2.1 (congrArg some e.symm)
  · intro a ha e
    exact (Front.clear_iff.mp ha).2.2 (congrArg some e.symm)

theorem Good.post_valid [Fintype R] {σ : Bit →+* K} (h : Good σ v A s u)
    (rm : Removed s t p.e p.f) (valid : t.Valid w)
    (step : Progress v w p.e p.f) (hi : A i = p.v) (hj : A j = p.w) :
    Good σ w (update p A) t (post u i j) := by
  have adv := h.pivot (rm.change (h.lower.request step.picked) A) valid step
  have upperStep : Progress (next σ v A) (next σ w (update p A)) i j :=
    nextLevel p σ step A hi hj
  have clear := h.upper.clear upperStep
    (.ordinary h.upper (liveLeft upperStep.picked))
    (.ordinary h.upper (liveLeft (swap upperStep.picked)))
  refine ⟨valid,?_,adv.cert.restrict (Front.clear_refines _ _ _).kept rfl⟩
  intro a ha
  have ca := Front.clear_iff.mp (clear.live a ha)
  exact Front.clear_iff.mpr ⟨adv.live _ ha,ca.2⟩

end Commit

end GMP.Panels
