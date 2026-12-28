import GMP.Four.Different

/-!
# The last anchor case and the four-endpoint lemma
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem apart (a : m.Two y x z) {j : Bool}
    (k : (m.aux y p).hit j (m.T.side x)) (l : (m.aux y p).hit (!j) (m.T.side z)) :
    ¬ m.Connected y p x z := by
  rintro ⟨i,r,s⟩
  have hx := Quad.alt ((Quad.perm_touch _ p _).mpr a.tx) k
  have hz := Quad.alt ((Quad.perm_touch _ p _).mpr a.tz) l
  cases j <;> cases i <;> first | exact hx r | exact hz s

theorem late (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p)
    (pair : (m.rep A).Duo x z) (le : m.low.level y ≤ m.base A)
    (bad : (m.aux y p).Both (m.value A)) : m.cuts.color A = m.low.color y := by
  obtain ⟨r,rA,u⟩ := Support.On.exists (bad false)
  obtain ⟨s,sA,v⟩ := Support.On.exists (bad true)
  have free (j) (hj : j ∈ m.rep A) : m.Free (m.base A) j := by
    rcases pair.all hj with rfl|rfl
    · exact h.free pair
    · exact h.free pair.swap
  have clr := clean h prev a
  have fr := (free _ rA).le le
  have fs := (free _ sA).le le
  have hit : m.Two y r s :=
    ⟨fr,fs,clr.touched (a := false) fr u,clr.touched (a := true) fs v⟩
  have eq : m.low.level y = m.base A := le.eq_of_not_lt
    (fun lt => (free _ rA).missed y lt hit.tx)
  have differ := apart (p := p) (j := false) hit u v
  have ne : r ≠ s := by
    rintro rfl
    exact clr _ fr (fun j => by cases j; exact u; exact v)
  obtain ⟨d,lt,g,id⟩ := different h prev a hit differ
  have dA : (m.rep A).Duo r s := ⟨rA,sA,ne⟩
  apply color h dA
  intro j p'
  have level : m.low.level j = m.low.level y := p'.level.trans eq.symm
  obtain ⟨q,chosen⟩ := h.choose j
  have ans := located h (by rw [level]; exact prev) chosen
  exact (ans.color (p'.pair h dA) d (lt.trans_eq level.symm) g).symm.trans id

theorem accurate (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p) :
    m.Accurate y p := by
  intro A level diff bad
  apply diff
  by_cases e : ∃ x z, (m.rep A).Duo x z ∧ m.low.level y ≤ m.base A
  · obtain ⟨_,_,pair,le⟩ := e
    exact late h prev a pair le bad
  push Not at e
  exact first_cases h prev a level (fun k => e _ _ k) bad

theorem resolve_of (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p) :
    m.Resolved y p := ⟨clean h prev a,accurate h prev a,located h prev a⟩

theorem Sound.below (h : m.Sound) (i : ℕ) : m.Below i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro y hy
    obtain ⟨p,ok⟩ := h.choose y
    exact ⟨p,resolve_of h (ih _ hy) ok⟩

theorem Sound.resolve (h : m.Sound) (a : m.Permitted y p) : m.Resolved y p :=
  resolve_of h (h.below _) a

end Scene
end GMP.Four
