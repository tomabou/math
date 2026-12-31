import NR53.AlarmWalk

/-! An exact universal property for the returned doubled time. The only possible constraints before the deadline come from positive, currently blocking registrations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}

def Safe (u : Plan) (P : Clocks) (K : Keys) (r : Addr → Bool) (D q : ℤ) :=
  q ≤ D ∧ ∀ x, registered u P K x → 0 < alarm u P K x → r x = true → q ≤ alarm u P K x

theorem tighten_iff {q v : ℤ} {g : Bool} (l : v ≤ D) :
    q ≤ tighten D v g ↔ q ≤ D ∧ (0 < v → g = true → q ≤ v) := by
  by_cases e : 0 < v
  · cases g <;> simp [tighten,e,e.not_ge]
    omega
  · simp [tighten,e,le_of_not_gt e]

theorem Safe.cut {q : ℤ} (a : registered u P K x) (l : alarm u P K x ≤ D) :
    Safe u P K r₀ D q ↔
      Safe u P (eraseKey K x) r₀ (tighten D (alarm u P K x) (r₀ x)) q := by
  constructor
  · rintro ⟨e,g⟩
    refine ⟨(tighten_iff l).mpr ⟨e,g x a⟩,fun y h => ?_⟩
    obtain ⟨v,r⟩ := erase_registered.mp h
    rw [erase_alarm v]
    exact g y r
  · rintro ⟨e,g⟩
    obtain ⟨t,v⟩ := (tighten_iff l).mp e
    refine ⟨t,fun y h => ?_⟩
    by_cases m : y = x
    · subst y;exact v
    specialize g y (erase_registered.mpr ⟨m,h⟩)
    rwa [erase_alarm m] at g

theorem Both.clear (v : Both u P K z) (l : test D (winning u z) = false)
    (a : registered u P K x) : D < alarm u P K x := by
  obtain ⟨r,s⟩ := v.bounds a
  by_contra! g
  have h := test_iff.mpr ⟨r,s.trans g⟩
  simp [l] at h

theorem Walk.width (a : Walk u r₀ z D f k) (v : Both u P K z)
    (m : Room u P h) (w : D ≤ 2*(h:ℤ)) (q : ℤ) :
    q ≤ f.1 ↔ Safe u P K r₀ D q := by
  induction a generalizing K with
  | stop l =>
    exact ⟨fun e => ⟨e,fun _ t _ _ => e.trans (v.clear l t).le⟩,And.left⟩
  | @take z D f k l _ ih =>
    obtain ⟨e,t⟩ := v.step m w l
    have g := t.trans_le (test_iff.mp l).2
    rw [Safe.cut e g,t]
    exact ih (v.discard (registered_iff.mp e).1) ((limit_le l).trans w)

/-! At the end the exact survivors are the stationary keys and those past the returned time. No still-future event was discarded by the search. -/
def Remains (u : Plan) (P : Clocks) (K L : Keys) (q : ℤ) :=
  ∀ y, (registered u P K y ∧ alarm u P K y ≤ q → score L y = 0) ∧
    (¬(registered u P K y ∧ alarm u P K y ≤ q) → score L y = score K y)

theorem Remains.before (a : registered u P K x) (l : alarm u P K x ≤ D)
    (v : Remains u P (eraseKey K x) L D) : Remains u P K L D := by
  intro y
  specialize v y
  by_cases g : y = x
  · subst y
    simpa [erase_registered,a,l] using v
  simpa [erase_registered,g,erase_alarm g,erase_other g] using v

theorem Walk.remains (a : Walk u r₀ z D f k) (v : Both u P K z)
    (m : Room u P h) (w : D ≤ 2*(h:ℤ)) :
    ∃ L, Both u P L f.2.1 ∧ (stock u L).card + k = (stock u K).card ∧
      Remains u P K L f.1 := by
  induction a generalizing K with
  | stop l =>
    refine ⟨K,v,rfl,fun _ => ⟨fun t => ?_,fun _ => rfl⟩⟩
    exact ((v.clear l t.1).not_ge t.2).elim
  | @take z D f k l rec₀ ih =>
    obtain ⟨e,t⟩ := v.step m w l
    have r := v.discard (registered_iff.mp e).1
    have b := (limit_le (r₀:=r₀) l).trans w
    obtain ⟨L,g,s,o⟩ := ih r b
    refine ⟨L,g,(congrArg Nat.succ s).trans e.drop,Remains.before e ?_ o⟩
    change alarm u P K (point u z) ≤ f.1
    rw [t,rec₀.width r m b]
    constructor
    · have q := (test_iff.mp l).2
      unfold limit tighten
      split_ifs <;> omega
    · intro y c _ _
      obtain ⟨j,p⟩ := erase_registered.mp c
      rw [erase_alarm j]
      exact (v.bounds p).2

/-! The list appended during return contains each tagged pair at most once. No auxiliary visited vector is needed. -/
@[simp] theorem unlisted : ¬listed nil y := by simp [listed,nil]
@[simp] theorem distinct_nil : distinct nil := by simp [distinct,nil]

@[simp] theorem pushed : listed (push a₀ x) y ↔ y = x ∨ listed a₀ y := by
  constructor
  · rintro ⟨i,l,e⟩
    change i < a₀.1 + 1 at l
    change store a₀.2 a₀.1 x i = y at e
    by_cases h : i = a₀.1
    · rw [h,store_same] at e;exact .inl e.symm
    · rw [store_other _ _ h] at e;exact .inr ⟨i,by omega,e⟩
  · rintro (rfl|⟨i,l,e⟩)
    · exact ⟨a₀.1,Nat.lt_succ_self _,store_same ..⟩
    · exact ⟨i,Nat.lt_succ_of_lt l,(store_other _ _ l.ne).trans e⟩

theorem distinct.push (g : distinct a₀) (l : ¬listed a₀ x) : distinct (Alarm.push a₀ x) := by
  intro i a j b e
  change i < a₀.1 + 1 at a
  change j < a₀.1 + 1 at b
  change store a₀.2 a₀.1 x i = store a₀.2 a₀.1 x j at e
  by_cases r : i = a₀.1 <;> by_cases s : j = a₀.1
  · exact r.trans s.symm
  · rw [r,store_same,store_other _ _ s] at e
    exact (l ⟨j,by omega,e.symm⟩).elim
  · rw [s,store_same,store_other _ _ r] at e
    exact (l ⟨i,by omega,e⟩).elim
  · rw [store_other _ _ r,store_other _ _ s] at e
    exact g _ (by omega) _ (by omega) e

theorem reported :
    listed (report D x f).2.2 y ↔ (y = x ∧ D = f.1) ∨ listed f.2.2 y := by
  simp only [report]
  split_ifs <;> simp [*]

theorem distinct.report (g : distinct f.2.2) (l : ¬listed f.2.2 x) :
    distinct (Alarm.report D x f).2.2 := by
  simp only [Alarm.report]
  split
  · exact g.push l
  · exact g

/-! The algorithm reports every registered pair attaining the returned time, with neither a nonzero test nor a part-membership filter in this statement. Each directed pair occurs at most once. -/
def At (u : Plan) (P : Clocks) (K : Keys) (q : ℤ) (y : Addr) :=
  registered u P K y ∧ alarm u P K y = q

theorem at_drop : At u P (eraseKey K x) D y ↔ y ≠ x ∧ At u P K D y := by
  unfold At
  rw [erase_registered]
  by_cases e : y = x
  · simp [e]
  simp [e,erase_alarm e]

theorem Walk.tied (a : Walk u r₀ z D f k) (v : Both u P K z)
    (m : Room u P h) (w : D ≤ 2*(h:ℤ)) :
    distinct f.2.2 ∧ (∀ y, listed f.2.2 y ↔ At u P K f.1 y) ∧ f.2.2.1 ≤ k := by
  induction a generalizing K with
  | stop l =>
    refine ⟨distinct_nil,fun y => ⟨fun b => (unlisted b).elim,fun b => ?_⟩,le_rfl⟩
    obtain ⟨t,g⟩ := b
    have s := v.bounds t
    have c := test_iff.mpr ⟨s.1,s.2.trans g.le⟩
    simp [l] at c
  | @take z D f k l _ ih =>
    obtain ⟨e,t⟩ := v.step m w l
    obtain ⟨u₁,u₂,u₃⟩ := ih (v.discard (registered_iff.mp e).1) ((limit_le l).trans w)
    refine ⟨u₁.report (fun y => (at_drop.mp ((u₂ _).mp y)).1 rfl),fun y => ?_,?_⟩
    · rw [reported,u₂,at_drop]
      change _ ↔ At _ _ _ f.1 y
      by_cases j : y = point u z
      · subst y;simp [At,e,t]
      · simp [j]
    · simp only [report];split
      · exact Nat.succ_le_succ u₃
      · exact Nat.le_succ_of_le u₃

/-! Joint specification for one scan. Its stopping time is the exact minimum, it reports equality ties in both directions, and it preserves all registrations after the stop. -/
structure Found (u : Plan) (P : Clocks) (K : Keys) (z : Banks) (r : Addr → Bool)
    (D : ℤ) (f : Result) (k : ℕ) : Prop where
  ran : Walk u r z D f k
  width : ∀ q, q ≤ f.1 ↔ Safe u P K r D q
  unique : distinct f.2.2
  ties : ∀ y, listed f.2.2 y ↔ At u P K f.1 y
  length : f.2.2.1 ≤ k
  after : ∃ L, Both u P L f.2.1 ∧ (stock u L).card + k = (stock u K).card ∧
    Remains u P K L f.1

theorem Walk.found (a : Walk u r₀ z D f k) (v : Both u P K z)
    (m : Room u P h) (w : D ≤ 2*(h:ℤ)) : Found u P K z r₀ D f k := by
  obtain ⟨o,s,c⟩ := a.tied v m w
  exact ⟨a,a.width v m w,o,s,c,a.remains v m w⟩

theorem Found.safe (a : Found u P K z r₀ D f k) : Safe u P K r₀ D f.1 :=
  (a.width _).mp le_rfl

theorem Found.hit (a : Found u P K z r₀ D f k) (e : f.1 < D) :
    ∃ y, listed f.2.2 y ∧ 0 < f.1 ∧ r₀ y = true := by
  have t : ¬Safe u P K r₀ D (f.1+1) := fun h => by have := (a.width _).mpr h;omega
  unfold Safe at t
  push Not at t
  obtain ⟨y,r,v,g,d⟩ := t (by omega)
  have s := a.safe.2 y r v g
  exact ⟨y,(a.ties y).mpr ⟨r,by omega⟩,by omega,g⟩

theorem Found.integral (a : Found u P K z r₀ D f k) (l : Even D)
    (v : ∀ y, registered u P K y → 0 < alarm u P K y → r₀ y = true →
      Even (alarm u P K y)) : Even f.1 := by
  rcases a.safe.1.eq_or_lt with e|e
  · rwa [e]
  obtain ⟨y,j,p,c⟩ := a.hit e
  obtain ⟨t,g⟩ := (a.ties y).mp j
  exact g ▸ v y t (g.symm ▸ p) c

end NR53.Alarm
