import Rank2.Internal.NajiAnchor
/-! Chords away from the added vertex have monochromatic interiors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
open Set
variable {V : Type} {E : V → V → Prop} {M : V → Prop} {p m : V → ℕ}
    {g : V → Bit} {i j k : V} {c s : Bit} {x y : ℕ}

def opp (c : Bit) : Bit := 1 - c
@[simp] theorem opp_opp (c : Bit) : opp (opp c) = c := by simp [opp]
@[simp] theorem opp_ne (c : Bit) : opp c ≠ c := by rcases binary c with rfl|rfl <;> decide
@[simp] theorem ne_opp (c : Bit) : c ≠ opp c := (opp_ne _).symm
theorem opp_eq {c d : Bit} : opp c = d ↔ c ≠ d := by
  rcases binary c with rfl|rfl <;> rcases binary d with rfl|rfl <;> decide

@[simp] theorem select_one (p m : V → ℕ) (i : V) : select p m i 1 = p i := ite_eq_left rfl
@[simp] theorem select_zero (p m : V → ℕ) (i : V) : select p m i 0 = m i :=
  ite_eq_right zero_ne_one

def Paint (M : V → Prop) (p m : V → ℕ) (g : V → Bit) (c : Bit) (x : ℕ) :=
  ∃ i s, x = select p m i s ∧ c = if M i then s else g i

theorem Paint.pivot (h : M i) (p m : V → ℕ) (g : V → Bit) (c : Bit) :
    Paint M p m g c (select p m i c) := ⟨i,c,rfl,(ite_eq_left h).symm⟩

theorem Paint.outer (h : ¬M i) (p m : V → ℕ) (g : V → Bit) (s : Bit) :
    Paint M p m g (g i) (select p m i s) := ⟨i,s,rfl,(ite_eq_right h).symm⟩

theorem Diagram.apart_of_select (q : Diagram E p m) (h : i ≠ j) (s : Bit) :
    select p m j s ≠ p i ∧ select p m j s ≠ m i := by
  rcases binary s with rfl|rfl
  · rw [select_zero]; exact ⟨(q.apart i j).symm,q.right.ne h.symm⟩
  · rw [select_one]; exact ⟨q.left.ne h.symm,q.apart j i⟩

theorem Diagram.select_inj (q : Diagram E p m) (h : select p m i c = select p m j s) :
    i = j ∧ c = s := by
  rcases binary c with rfl|rfl <;> rcases binary s with rfl|rfl <;> simp at h
  · exact ⟨q.right h,rfl⟩
  · exact ((q.apart j i) h.symm).elim
  · exact ((q.apart i j) h).elim
  · exact ⟨q.left h,rfl⟩

theorem Oriented.unique (q : Oriented E M p m g) (h : Paint M p m g c x)
    (k : Paint M p m g s x) : c = s := by
  obtain ⟨i,b,rfl,rfl⟩ := h
  obtain ⟨j,t,he,rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := q.select_inj he
  rfl

theorem Diagram.opposite (q : Diagram E p m) (n : i ≠ j) (e : ¬E i j) (s : Bit) :
    span (p i) (m i) (select p m j s) = labels p m i j := by
  rcases binary s with rfl|rfl
  · rw [select_zero]; exact q.far n e
  · rw [select_one]; rfl

theorem Oriented.mix (q : Oriented E M p m g) (h : ¬ M i) (k : M j) (s : Bit) :
    span (p i) (m i) (select p m j s) = test (E i j ∧ g i = s) := by
  by_cases e : E i j
  · rcases binary s with rfl|rfl
    · rw [select_zero,q.toDiagram.close e,q.enter i j h k e]
      rcases binary (g i) with hi|hi <;> simp [test,e,hi]
    · rw [select_one]
      change labels p m i j = _
      rw [q.enter i j h k e]
      rcases binary (g i) with hi|hi <;> simp [test,e,hi]
  · have n : i ≠ j := fun eq => h (eq.symm ▸ k)
    rw [q.toDiagram.opposite n e s,q.absent i j h k e]
    simp [test,e]

theorem Oriented.ex_select (q : Oriented E M p m g)
    (n : i ≠ j) (e : ¬E i j) (hi : i ≠ k) (hj : j ≠ k) (s : Bit) :
    span (p i) (m i) (select p m k s) = labels p m i j ∨
    span (p j) (m j) (select p m k s) = labels p m j i :=
  let a := q.apart_of_select hi s
  let b := q.apart_of_select hj s
  q.toDiagram.exclusive n e _ a.1 a.2 b.1 b.2

theorem Oriented.universal (q : Oriented E M p m g) (hu : ¬M i) (hw : ¬M j)
    (hc : g i ≠ g j) (hin : labels p m i j = 1) {x : V} (hx : M x) (e : E j x) :
    ∀ y, M y → E j y := by
  have n : i ≠ j := fun h => hc (h ▸ rfl)
  have far : ¬E i j := fun h => hc (q.mono i j hu hw h)
  have step (z : V) (hz : M z) : test (E j z) = labels p m j i := by
    have hn : i ≠ z := fun h => hu (h.symm ▸ hz)
    have hm : j ≠ z := fun h => hw (h.symm ▸ hz)
    have t := q.ex_select n far hn hm (g j)
    rw [q.mix hu hz,q.mix hw hz] at t
    simpa [hc,hin,test] using t
  intro y hy
  exact test_one.mp ((step y hy).trans ((step x hx).symm.trans (test_one.mpr e)))

theorem Oriented.no_other (q : Oriented E M p m g) (hu : ¬M i) (hw : ¬M j)
    (hc : g i ≠ g j) : labels p m i j = 0 := by
  by_contra hn
  let D := {w | ¬M w ∧ g i ≠ g w ∧ labels p m i w = 1}
  have hj : j ∈ D := ⟨hw,hc,(binary _).resolve_left hn⟩
  have sub : Dᶜ.Subsingleton := by
    refine q.firm D ⟨j,hj⟩ ?_
    intro w hw' x hx e
    have mx : M x := by
      by_contra en
      have sx := (q.mono w x hw'.1 en e)
      have gx : g i ≠ g x := fun h => hw'.2.1 (h.trans sx.symm)
      have iw : ¬E i w := fun h => hw'.2.1 (q.mono i w hu hw'.1 h)
      have ix : ¬E i x := fun h => gx (q.mono i x hu en h)
      have he := q.toDiagram.line e iw ix
      exact hx ⟨en,gx,he.symm.trans hw'.2.2⟩
    exact ⟨mx,fun y _ my => q.universal hu hw'.1 hw'.2.1 hw'.2.2 mx e y my⟩
  obtain ⟨x,hx,y,hy,ne⟩ := q.many
  exact ne (sub (fun h => h.1 hx) (fun h => h.1 hy))

theorem Oriented.clear (q : Oriented E M p m g) (hu : ¬M i) (hx : Paint M p m g (opp (g i)) x) :
    x ≠ p i ∧ x ≠ m i ∧ span (p i) (m i) x = 0 := by
  obtain ⟨j,s,rfl,h⟩ := hx
  have n : i ≠ j := by
    intro he
    subst j
    simp [hu] at h
  refine ⟨(q.apart_of_select n s).1,(q.apart_of_select n s).2,?_⟩
  by_cases hj : M j
  · rw [ite_eq_left hj] at h
    rw [q.mix hu hj,← h]
    simp [test]
  · rw [ite_eq_right hj] at h
    have hc := opp_eq.mp h
    have ne : ¬E i j := fun e => hc (q.mono i j hu hj e)
    rw [q.toDiagram.opposite n ne,q.no_other hu hj hc]

end Rank2.Internal.Naji
