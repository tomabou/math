import Rank2.Internal.NajiWord

/-! Two noncrossing chords have disjoint far sides. This local fact
gives both the line and the angle equations of the binary system. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {a b x y z : ℕ}

theorem exclusive_linear (ab : a < b) (xy : x < y) (_ax : a ≠ x) (ay : a ≠ y)
    (bx : b ≠ x) (by' : b ≠ y) (zb : z ≠ b) (zy : z ≠ y)
    (h : span a b x = span a b y) (k : span x y a = span x y b) :
    span a b z = span a b x ∨ span x y z = span x y a := by
  rw [span_linear ab bx.symm,span_linear ab by'.symm,test_eq] at h
  rw [span_linear xy ay,span_linear xy by',test_eq] at k
  rw [span_linear ab zb,span_linear ab bx.symm,span_linear xy zy,span_linear xy ay,
    test_eq,test_eq]
  omega

theorem exclusive_semi (ab : a < b) (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y)
    (bx : b ≠ x) (by' : b ≠ y) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y)
    (h : span a b x = span a b y) (k : span x y a = span x y b) :
    span a b z = span a b x ∨ span x y z = span x y a := by
  rcases lt_or_gt_of_ne xy with e|e
  · exact exclusive_linear ab e ax ay bx by' zb zy h k
  · have k' : span y x a = span y x b := by rw [span_rev xy.symm,k,span_rev xy.symm]
    rcases exclusive_linear ab e ay ax by' bx zb zx h.symm k' with q|q
    · left; exact q.trans h.symm
    · right; rw [span_rev xy,q,span_rev xy]

theorem exclusive (ab : a ≠ b) (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y)
    (bx : b ≠ x) (by' : b ≠ y) (za : z ≠ a) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y)
    (h : span a b x = span a b y) (k : span x y a = span x y b) :
    span a b z = span a b x ∨ span x y z = span x y a := by
  rcases lt_or_gt_of_ne ab with e|e
  · exact exclusive_semi e xy ax ay bx by' zb zx zy h k
  · have h' : span b a x = span b a y := by rw [span_rev ab.symm,h,span_rev ab.symm]
    rcases exclusive_semi e xy bx by' ax ay za zx zy h' k.symm with q|q
    · left; rw [span_rev ab,q,span_rev ab]
    · right; exact q.trans k.symm

theorem span_cross (h : a ≠ x) (u : a ≠ y) (v : b ≠ x) (w : b ≠ y)
    (e : chord a b x y = 1) : span a b x ≠ span x y a := by
  have ha := (chord_ne e).1
  have hx := (chord_ne e).2
  rw [chord_separates ha v.symm w.symm] at e
  rw [span_eq ha v.symm,span_eq hx u,Ne,test_eq]
  unfold Inside at *
  omega

variable {V : Type} {E : V → V → Prop} {p m : V → ℕ} {i j k : V}

theorem Diagram.symm (q : Diagram E p m) (e : E i j) : E j i := by
  obtain ⟨n,h⟩ := (q.graph i j).mp e
  rw [chord_switch (q.left.ne n) (q.apart i j) (q.apart j i).symm (q.right.ne n)] at h
  exact (q.graph j i).mpr ⟨n.symm,h⟩

theorem Diagram.ne (q : Diagram E p m) (e : E i j) : i ≠ j := ((q.graph i j).mp e).1

theorem Diagram.edge (q : Diagram E p m) (e : E i j) : labels p m i j - labels p m j i = 1 :=
  let n := q.ne e
  bit_ne.mpr (span_cross (q.left.ne n) (q.apart i j) (q.apart j i).symm (q.right.ne n)
    ((q.graph i j).mp e).2)

theorem Diagram.exclusive (q : Diagram E p m) (n : i ≠ j) (e : ¬ E i j)
    (x : ℕ) (xp : x ≠ p i) (xm : x ≠ m i) (yp : x ≠ p j) (ym : x ≠ m j) :
    span (p i) (m i) x = labels p m i j ∨ span (p j) (m j) x = labels p m j i :=
  Naji.exclusive (q.apart i i) (q.apart j j) (q.left.ne n) (q.apart i j)
    (q.apart j i).symm (q.right.ne n) xp xm yp ym
    (q.far n e).symm (q.far n.symm (mt q.symm e)).symm

theorem Diagram.ex_first (q : Diagram E p m) (n : i ≠ j) (e : ¬ E i j)
    (ik : i ≠ k) (jk : j ≠ k) :
    labels p m i k = labels p m i j ∨ labels p m j k = labels p m j i :=
  q.exclusive n e (p k) (q.left.ne ik.symm) (q.apart k i) (q.left.ne jk.symm) (q.apart k j)

theorem Diagram.ex_last (q : Diagram E p m) (n : i ≠ j) (e : ¬ E i j)
    (ik : i ≠ k) (jk : j ≠ k) :
    span (p i) (m i) (m k) = labels p m i j ∨ span (p j) (m j) (m k) = labels p m j i :=
  q.exclusive n e (m k) (q.apart i k).symm (q.right.ne ik.symm)
    (q.apart j k).symm (q.right.ne jk.symm)

theorem Diagram.line (q : Diagram E p m) (e : E j k) (a : ¬E i j) (b : ¬E i k) :
    labels p m i j = labels p m i k := by
  have ij : i ≠ j := fun h => b (h ▸ e)
  have ik : i ≠ k := fun h => a (h ▸ q.symm e)
  by_contra h
  have first := (q.ex_first ij a ik (q.ne e)).resolve_left (Ne.symm h)
  have last := q.ex_last ij a ik (q.ne e)
  rw [q.far ik b] at last
  have unequal := bit_ne.mp (show labels p m j k - span (p j) (m j) (m k) = 1 from
    ((q.graph j k).mp e).2)
  exact unequal (first.trans (last.resolve_left (Ne.symm h)).symm)

theorem bits_angle (a b c d : Bit) (f : a = c ∨ b = d)
    (l : a-1 = c ∨ b-1 = d) : a-b+d-c = 1 := by
  revert a b c d
  decide +kernel
theorem Diagram.angle (q : Diagram E p m) (n : i ≠ j) (a : ¬E i j) (b : E i k) (c : E j k) :
    labels p m k i - labels p m k j + labels p m j i - labels p m i j = 1 := by
  have first := q.ex_first n a (q.ne b) (q.ne c)
  have last := q.ex_last n a (q.ne b) (q.ne c)
  rw [q.close b,q.close c] at last
  have q' := bits_angle _ _ _ _ first last
  linear_combination (norm := abel) q' + q.edge (q.symm b) - q.edge (q.symm c)

theorem Diagram.valid (q : Diagram E p m) : Eqns E (labels p m) 1 :=
  ⟨fun h => q.edge h,fun h a b => q.line h a b,fun n a b c => q.angle n a b c⟩

end Rank2.Internal.Naji
