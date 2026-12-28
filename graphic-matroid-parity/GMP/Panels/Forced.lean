import GMP.Panels.Probe

/-!
# A forced private entrance and its possible high exit

When the step immediately preceding the private entrance is unused,
the entrance has support in one lower color. Tests involving the other
column need not inspect rows of that color. A high exit has a singleton
color until its first merge. Every comparison up to that point had the
same forced entrance, allowing for initially equal copies.
-/

namespace GMP.Panels

open UMP.Root

variable {R J X K : Type} {s : Front R} {u v : Front J} {A : Table R J}
  {x d i j : J} {a b D : R}

def Front.Singleton (u : Front J) (x : J) : Prop := ∀ z, u.tint z = u.tint x → z = x

/-- The only possible prior merge of x was with an entrance already tied to d. -/
def Front.Forced (u : Front J) (x d : J) : Prop := u.Singleton x ∨ u.tint x = u.tint d

theorem Front.Forced.single (h : u.Forced x d) {z : J}
    (eq : u.tint z = u.tint d) (req : u.Request x z) : u.Singleton x :=
  h.resolve_right (fun same => req.2.2 (same.trans eq.symm))

variable [DecidableEq J]

theorem Front.Forced.erase (h : u.Forced x d) (i : J) : (u.erase i).Forced x d := h

theorem Front.Forced.join (h : u.Forced x d)
    (l : i = x → u.tint j = u.tint d) (r : j = x → u.tint i = u.tint d) :
    (u.join i j).Forced x d := by
  have merged : (u.join i j).tint i = (u.join i j).tint j := by
    simp [Front.join,merge]
  have ref := u.refines_join i j
  rcases h with one | tie
  · by_cases e : i = x
    · exact .inr ((e ▸ merged : (u.join i j).tint x = (u.join i j).tint j).trans
        (ref.same _ _ (l e)))
    by_cases f : j = x
    · exact .inr ((f ▸ merged.symm : (u.join i j).tint x = (u.join i j).tint i).trans
        (ref.same _ _ (r f)))
    left
    intro z hz
    rcases Front.join_tint hz with eq | ⟨_,xz⟩
    · exact one z eq
    · exact (xz.elim (fun w => e (one _ w.symm)) (fun w => f (one _ w.symm))).elim
  · exact .inr (ref.same _ _ tie)

omit [DecidableEq J] in
theorem Front.Forced.keep (h : u.Forced x d) (same : v.tint = u.tint) : v.Forced x d := by
  simpa only [Front.Forced,Front.Singleton,same] using h

/-- No nonzero witness for x is needed when its color is a singleton. -/
theorem Certified.isolated (h : Certified A s u) (req : u.Request x d)
    (one : u.Singleton x) (nz : s.Hit (A d)) (sx : s.On (A x) D) (sd : s.On (A d) D) :
    Certified A s (u.join x d) := by
  by_cases hit : s.Hit (A x)
  · exact h.join_support req.1 req.2.1 hit nz sx sd
  intro i j hi hj eq ni nj
  have off {z : J} (nh : s.Hit (A z)) : u.tint z ≠ u.tint x :=
    fun e => hit (one z e ▸ nh)
  rcases Front.join_tint eq with e | ⟨l,r⟩
  · exact h _ _ hi hj e ni nj
  · exact h _ _ hi hj ((l.resolve_left (off ni)).trans (r.resolve_left (off nj)).symm) ni nj


/-- Semantic interface shared by ordinary and forced comparisons. -/
def Answered (A : Table R J) (s : Front R) (u : Front J) (i j : J) (e : Event R) : Prop :=
  Correct s (A i) (A j) e ∨ ∃ D, e = .mono D ∧ u.Singleton i ∧
    s.Hit (A j) ∧ s.On (A i) D ∧ s.On (A j) D

omit [DecidableEq J] in
theorem Answered.descend (h : Answered A s u i j (.down a b)) :
    s.Request a b ∧ Cross (A i) (A j) a b :=
  h.resolve_right (by rintro ⟨_,eq,_⟩; contradiction)

section

variable [Field K] [Fintype R] {w : R → X → K} {σ : Bit →+* K} {e : Event R}

theorem Answered.update (h : Answered A s u i j e)
    (good : Good σ w A s u) (req : u.Request i j) :
    Good σ w A s (e.act u i j) := by
  rcases h with ordinary | ⟨D,rfl,one,nz,si,sj⟩
  · exact ordinary.update good req
  · exact ⟨good.lower,good.live,good.cert.isolated req one nz si sj⟩

theorem Answered.fail (h : Answered A s u i j e)
    (good : Good σ w A s u) (req : u.Request i j) (miss : e.miss) :
    ¬ Independent (next σ w A i) (next σ w A j) :=
  fun ind => Event.reject miss u i j ((h.update good req).upper.request ind)

end

/-- The only query to the ambiguous column excludes the private color. -/
def byPrivate (s : Front R) (find : Search R) (c d : R → Bit) : Event R :=
  match find d none with
  | none => .eraseRight
  | some a =>
    match find c (some (s.tint a)) with
    | none => .mono (s.tint a)
    | some b => .down b a

omit [DecidableEq J] in
theorem byPrivate_answered (one : u.Singleton x) (support : s.On (A d) D)
    {find : Search R} (law : SearchLaw s find) :
    Answered A s u x d (byPrivate s find (A x) (A d)) := by
  unfold byPrivate
  cases h : find (A d) none with
  | none => exact .inl (law.empty h)
  | some a =>
    obtain ⟨ha,na,_⟩ := law.found _ _ _ h
    have eq := support a ha na
    dsimp only
    cases l : find (A x) (some (s.tint a)) with
    | none => exact .inr ⟨_,rfl,one,⟨a,ha,na⟩,law.support l,eq.symm ▸ support⟩
    | some b =>
      obtain ⟨hb,nb,off⟩ := law.found _ _ _ l
      have diff : s.tint b ≠ s.tint a := fun e => off (congrArg some e.symm)
      have z : A d b = 0 :=
        Classical.byContradiction (fun ne => diff ((support b hb ne).trans eq.symm))
      left
      refine ⟨⟨hb,ha,diff⟩,?_⟩
      unfold Cross
      rw [z,mul_zero]
      exact mul_ne_zero nb na

end GMP.Panels
