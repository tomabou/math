import Rank2.Internal.NajiGlue

/-! A binary symmetry interchanges the groups of the two endpoint
colors. Noncrossing marked chords occupy the same group. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
open Set
variable {V : Type} {E : V → V → Prop} {M : V → Prop} {p m : V → ℕ}
    {g : V → Bit} {i j k l : V} {c : Bit}

def twist (p m : V → ℕ) (i j : V) := before (p j) (m i) - before (p i) (m i)

theorem Diagram.twist_eq (q : Diagram E p m) (i j : V) :
    labels p m i j = before (p i) (p j) + twist p m i j := by
  rw [labels,span,before_rev (q.apart j i).symm,before_rev (q.apart i i).symm,twist]
  abel

theorem Oriented.twist (q : Oriented E M p m g) (hi : M i) (hj : M j) :
    Naji.twist p m i j = Naji.twist p m j i := by
  by_cases eq : i = j
  · subst i; rfl
  have h := bit_ne.mpr (q.strict i j hi hj eq)
  rw [q.twist_eq,q.twist_eq,before_rev (q.left.ne eq)] at h
  linear_combination (norm := abel) h + twice (before (p j) (p i))

theorem chord_twist (p m : V → ℕ) (i j k l : V) :
    chord (p i) (p j) (m k) (m l) = twist p m k i - twist p m k j -
      twist p m l i + twist p m l j := by
  rw [chord_eq]
  unfold twist
  abel

theorem Oriented.parallel (q : Oriented E M p m g)
    (hi : M i) (hj : M j) (hk : M k) (hl : M l) :
    chord (m i) (m j) (p k) (p l) = chord (p i) (p j) (m k) (m l) := by
  rw [chord_switch (q.apart k i).symm (q.apart l i).symm (q.apart k j).symm (q.apart l j).symm]
  rw [chord_twist p m,chord_twist p m,q.twist hi hk,q.twist hi hl,q.twist hj hk,q.twist hj hl]
  abel

def Together (M : V → Prop) (p m : V → ℕ) (i j : V) :=
  ∀ k l, M k → M l → chord (m k) (m l) (p i) (p j) = 0

theorem Together.refl (M : V → Prop) (p m : V → ℕ) (i : V) : Together M p m i i :=
  fun _ _ _ _ => sub_self _

theorem Together.symm (h : Together M p m i j) : Together M p m j i := by
  intro k l hk hl
  rw [chord_rev,h k l hk hl]

theorem Together.trans (h : Together M p m i j) (r : Together M p m j k) :
    Together M p m i k := by
  intro a b ha hb
  rw [chord_right _ _ _ (p j),h a b ha hb,r a b ha hb,zero_add]

theorem Oriented.together (q : Oriented E M p m g) (hi : M i) (hj : M j)
    (h : Glue M p m g c (select p m i c) (select p m j c)) : Together M p m i j := by
  intro k l hk hl
  have e := h _ _ (Paint.pivot hk p m g _) (Paint.pivot hl p m g _)
  rcases binary c with rfl|rfl
  · rw [q.parallel hk hl hi hj]
    simp only [select_zero,show opp 0 = 1 by decide,select_one] at e
    exact sub_eq_zero.mpr e
  · simp only [select_one,show opp 1 = 0 by decide,select_zero] at e
    exact sub_eq_zero.mpr e

set_option maxHeartbeats 1200000 in
theorem nested_order {a b c x y z : ℕ} (ab : a ≠ b) (_ac : a ≠ c) (_bc : b ≠ c)
    (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z)
    (bx : b ≠ x) (by' : b ≠ y) (bz : b ≠ z)
    (cx : c ≠ x) (cy : c ≠ y) (cz : c ≠ z)
    (xy : x ≠ y) (_xz : x ≠ z) (_yz : y ≠ z)
    (_h : span a x b = 1) (k : span a x y = 1) (u : span b y a = 0)
    (e : span a x c ≠ span c z a) (f : span b y c ≠ span c z b) :
    chord a b x z = 0 := by
  rw [span_eq ax bx,test_one] at _h
  rw [span_eq ax xy.symm,test_one] at k
  rw [span_eq by' ay,test_zero] at u
  rw [span_eq ax cx,span_eq cz az,Ne,test_eq] at e
  rw [span_eq by' cy,span_eq cz bz,Ne,test_eq] at f
  rw [chord_agree ab bx.symm bz.symm]
  unfold Inside at *
  omega

theorem Oriented.nested (q : Oriented E M p m g) (hi : M i) (hj : M j) (n : i ≠ j)
    (ne : ¬ E i j) (h : labels p m i j = 1) (hk : M k) :
    chord (p i) (p j) (m i) (m k) = 0 := by
  by_cases ik : i = k
  · subst k; exact sub_self _
  by_cases jk : j = k
  · subst k
    have c := (q.strict i j hi hj n)
    have t := (binary (labels p m j i)).resolve_right (by rw [← h]; exact c.symm)
    have d := (q.far n ne).trans h
    have a := q.left.ne n
    have b := q.right.ne n
    unfold labels at h t
    have ii := q.apart i i
    have ij := q.apart i j
    have ji := q.apart j i
    have jj := q.apart j j
    rw [span_eq ii ji,test_one] at h
    rw [span_eq jj ij,test_zero] at t
    rw [span_eq ii b.symm,test_one] at d
    rw [chord_agree a ji.symm jj.symm]
    unfold Inside at *
    omega
  exact nested_order (q.left.ne n) (q.left.ne ik) (q.left.ne jk)
    (q.apart i i) (q.apart i j) (q.apart i k)
    (q.apart j i) (q.apart j j) (q.apart j k)
    (q.apart k i) (q.apart k j) (q.apart k k)
    (q.right.ne n) (q.right.ne ik) (q.right.ne jk)
    h ((q.far n ne).trans h)
    ((binary (labels p m j i)).resolve_right (by rw [← h]; exact (q.strict i j hi hj n).symm))
    (q.strict i k hi hk ik) (q.strict j k hj hk jk)

theorem Oriented.nested_pair (q : Oriented E M p m g) (hi : M i) (hj : M j)
    (n : i ≠ j) (ne : ¬ E i j) (h : labels p m i j = 1) :
    Together M p m i j := by
  intro k l hk hl
  rw [chord_switch (q.apart i k).symm (q.apart j k).symm (q.apart i l).symm (q.apart j l).symm,
    chord_right _ _ _ (m i),chord_rev _ _ (m i) (m k),q.nested hi hj n ne h hk,
    q.nested hi hj n ne h hl,zero_add]

theorem Oriented.far_pair (q : Oriented E M p m g) (hi : M i) (hj : M j) (ne : ¬ E i j) :
    Together M p m i j := by
  by_cases e : i = j
  · subst j; exact Together.refl _ _ _ _
  rcases binary (labels p m i j) with h|h
  · have he := (binary (labels p m j i)).resolve_left (by rw [← h]; exact (q.strict i j hi hj e).symm)
    exact (q.nested_pair hj hi (Ne.symm e) (mt q.prime.symm ne) he).symm
  exact q.nested_pair hi hj e ne h

end Rank2.Internal.Naji
