import Rank2.Internal.NajiFusion
/-! Pick two gaps enclosing exactly the endpoints of one color. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
open Set
variable {V : Type} {E : V → V → Prop} {M : V → Prop} {p m : V → ℕ}
    {g : V → Bit} {c : Bit}

def Holes (M : V → Prop) (p m : V → ℕ) (g : V → Bit) (c : Bit) :=
  ∃ x y z, Paint M p m g c x ∧ Paint M p m g (opp c) y ∧ Paint M p m g c z ∧ x < y ∧ y < z

theorem Oriented.separates (q : Oriented E M p m g) {a b x y z : ℕ}
    (ha : Paint M p m g 1 a) (hb : Paint M p m g 1 b)
    (hx : Paint M p m g 0 x) (hy : Paint M p m g 0 y) (hz : Paint M p m g 0 z)
    (ax : a < x) (xb : x < b) : a < y ∧ y < b ∧ a < z ∧ z < b := by
  have aux (u : ℕ) (hu : Paint M p m g 0 u) : a < u ∧ u < b := by
    have n : u ≠ b := fun h => zero_ne_one (q.unique hu (h.symm ▸ hb))
    have k := q.disjoint ha hb hx hu
    rw [chord,sub_eq_zero,span_linear (ax.trans xb) xb.ne,span_linear (ax.trans xb) n,
      test_eq] at k
    exact k.mp ⟨ax,xb⟩
  have u := aux y hy
  exact ⟨u.1,u.2,aux z hz⟩

theorem Oriented.solid (q : Oriented E M p m g) : ∃ c, ¬Holes M p m g c := by
  by_cases h : Holes M p m g 1
  · refine ⟨0,?_⟩
    rintro ⟨x,y,z,hx,hy,hz,xy,yz⟩
    obtain ⟨a,d,b,ha,hd,hb,ad,db⟩ := h
    rw [show opp 0 = 1 by decide] at hy
    rw [show opp 1 = 0 by decide] at hd
    obtain ⟨ax,-,-,-⟩ := q.separates ha hb hd hx hz ad db
    exact zero_ne_one ((q.disjoint ha hy hx hz).symm.trans (chord_order ax xy yz))
  exact ⟨1,h⟩

theorem Oriented.minimum (q : Oriented E M p m g) (c : Bit) :
    ∃ a b, Paint M p m g c a ∧ Paint M p m g c b ∧
      ∀ x, Paint M p m g c x → a ≤ x ∧ x ≤ b := by
  have := q.prime.finite
  let S := {x | Paint M p m g c x}
  have hs : S.Finite := by
    apply (Set.finite_range (fun v : V × Bit => select p m v.1 v.2)).subset
    rintro x ⟨i,s,rfl,-⟩
    exact ⟨(i,s),rfl⟩
  obtain ⟨i,hi,-⟩ := q.many
  have hn : S.Nonempty := ⟨_,Paint.pivot hi p m g c⟩
  obtain ⟨a,ha,la⟩ := hs.exists_minimalFor id S hn
  obtain ⟨b,hb,lb⟩ := hs.exists_maximalFor id S hn
  refine ⟨a,b,ha,hb,?_⟩
  intro x hx
  constructor
  · rcases le_total a x with h|h
    · exact h
    · exact la hx h
  · rcases le_total x b with h|h
    · exact h
    · exact lb hx h

theorem Oriented.segment (q : Oriented E M p m g) :
    ∃ c a b, a ≤ b ∧
      ∀ x s, Paint M p m g s x → (a ≤ x ∧ x ≤ b ↔ s = c) := by
  obtain ⟨c,h⟩ := q.solid
  obtain ⟨a,b,ha,hb,r⟩ := q.minimum c
  refine ⟨c,a,b,(r a ha).2,?_⟩
  intro x s hx
  constructor
  · intro h'
    by_contra he
    have xa : x ≠ a := fun e => he (q.unique hx (e.symm ▸ ha))
    have xb : x ≠ b := fun e => he (q.unique hx (e.symm ▸ hb))
    rw [← opp_eq.mpr (Ne.symm he)] at hx
    exact h ⟨a,x,b,ha,hx,hb,by omega,by omega⟩
  · intro e
    subst s
    exact r x hx

def stretch (x : ℕ) := 3*x+1

theorem stretch_span (x y z : ℕ) : span (stretch x) (stretch y) (stretch z) = span x y z := by
  have h (i j : ℕ) : before (stretch i) (stretch j) = before i j := by
    rw [before,before,test_eq]
    unfold stretch
    omega
  simp only [span,h]

theorem Oriented.insert_chord (q : Oriented E M p m g) :
    ∃ A B, A ≠ B ∧ (∀ i, A ≠ stretch i) ∧ (∀ i, B ≠ stretch i) ∧
      ∀ i, chord A B (stretch (p i)) (stretch (m i)) = test (M i) := by
  obtain ⟨c,a,b,r,e⟩ := q.segment
  refine ⟨3*a,3*b+2,by omega,fun i => by unfold stretch; omega,fun i =>
    by unfold stretch; omega,?_⟩
  have sp (x : ℕ) (s : Bit) (h : Paint M p m g s x) :
      span (3*a) (3*b+2) (stretch x) = test (s = c) := by
    rw [span_linear (by omega) (by unfold stretch; omega),test_eq,← e x s h]
    unfold stretch
    omega
  intro i
  rw [chord]
  by_cases h : M i
  · have t := Paint.pivot h p m g 1
    have u := Paint.pivot h p m g 0
    rw [select_one] at t
    rw [select_zero] at u
    rw [sp _ _ t,sp _ _ u,test_one.mpr h]
    rcases binary c with rfl|rfl <;> simp [test]
  · have t := Paint.outer h p m g 1
    have u := Paint.outer h p m g 0
    rw [select_one] at t
    rw [select_zero] at u
    rw [sp _ _ t,sp _ _ u,test_zero.mpr h,sub_self]

end Rank2.Internal.Naji
