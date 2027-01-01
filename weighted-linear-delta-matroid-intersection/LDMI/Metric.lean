import LDMI.Parity

/-! Paths in the cut metric. For a fixed flower, its bud lies on every
path from an exterior point to an interior point. Its tip lies on the same
paths, one edge closer to the interior. -/
open Finset
open scoped symmDiff
namespace LDMI

variable {V K W : Type*} [DecidableEq V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {A : Mat V K} {f : Frame V} {d : Dual V W}
  {x y z b h : V} {L S : Finset V}
set_option linter.unusedSectionVars false

namespace Dual

theorem path (d : Dual V W) (x y z : V)
    (e : ∀ h ∈ d.cuts, (x ∈ d.inside h ↔ z ∈ d.inside h) →
       (y ∈ d.inside h ↔ z ∈ d.inside h)) :
    d.distance x z = d.distance x y + d.distance y z := by
  unfold distance; rw [← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  have := e h hh
  split <;> split <;> split <;> grind

theorem Valid.nn_slack (v : d.Valid A L) (hx : x ∈ L) (hy : y ∈ L) (e : Edge A x y) :
    0 ≤ d.slack x y := sub_nonneg.mpr (v.edge _ hx _ hy e)

theorem tight_iff (d : Dual V W) (A : Mat V K) (x y : V) :
    d.Tight A x y ↔ Edge A x y ∧ d.slack x y = 0 := by simp [Tight,slack,sub_eq_zero]

theorem Valid.pos_slack (v : d.Valid A L) (hx : x ∈ L) (hy : y ∈ L) (e : Edge A x y)
    (nt : ¬d.Tight A x y) : 0 < d.slack x y :=
  lt_of_le_of_ne (v.nn_slack hx hy e)
    (fun he => nt ((tight_iff ..).mpr ⟨e,he.symm⟩))

theorem Valid.shear (v : d.Valid A L) (hy : y ∈ L) {coeff : V → K}
    (hc : ∀ x ∈ L, coeff x ≠ 0 → d.distance x y ≤ d.a x - d.a y) :
    d.Valid (LDMI.shear A y coeff) L := by
  refine ⟨v.pos, ?_⟩
  intro i hi j hj he
  by_cases e : Edge A i j
  · exact v.edge _ hi _ hj e
  by_cases f : coeff i ≠ 0 ∧ Edge A y j
  · have g := v.edge _ hy _ hj f.2
    linarith only [g,hc i hi f.1,v.triangle i y j]
  have g : coeff j ≠ 0 ∧ Edge A i y := by
    unfold Edge LDMI.shear at *
    by_contra neg
    apply he
    rw [not_not.mp e]
    push Not at f neg
    have eq (a b : K) (h : a ≠ 0 → b = 0) : a * b = 0 := by
      by_cases ha : a = 0
      · rw [ha,zero_mul]
      · rw [h ha,mul_zero]
    rw [eq _ _ f, eq _ _ neg, zero_add, zero_add]
  linarith only [v.edge _ hi _ hy g.2, hc j hj g.1,v.triangle i y j,d.symm j y]

end Dual

namespace Lam

variable (l : Lam f d)
include l

theorem either (hb : b ∈ d.cuts) (hh : h ∈ d.cuts) (ne : b ≠ h) :
    d.bag h ⊆ d.inside b ∨ (∀ x ∈ d.bag b, x ∈ d.inside h ↔ b ∈ d.inside h) := by
  rcases l.nest b hb h hh ne with hs|hs|hs
  · exact Or.inr fun x hx => iff_of_true (hs hx) (hs (d.center b))
  · exact Or.inl hs
  · right
    intro x hx
    exact iff_of_false (fun he => disjoint_left.mp hs hx (d.under h he))
      (fun he => disjoint_left.mp hs (d.center b) (d.under h he))

theorem bt_dist (hb : b ∈ d.cuts) : d.distance b (f.mate b) = d.q b := by
  unfold Dual.distance
  rw [sum_eq_single_of_mem b hb]
  · simp [l.tip hb,l.out b hb]
  · intro h hh nh
    simp [(l.tip_iff hh hb),nh.symm]

theorem bud_path (hb : b ∈ d.cuts) (hx : x ∉ d.inside b) (hy : y ∈ d.inside b) :
    d.distance x y = d.distance x b + d.distance b y := by
  apply d.path
  intro h hh he
  by_cases eq : b = h
  · subst h; exact False.elim (hx (he.mpr hy))
  rcases l.either hb hh eq with g|g
  · have nx : x ∉ d.inside h := fun h' => hx (g (d.under h h'))
    have nb : b ∉ d.inside h := fun h' => l.out b hb (g (d.under h h'))
    exact iff_of_false nb (he.not.mp nx)
  · exact (g y (d.under b hy)).symm

theorem tip_path (hb : b ∈ d.cuts) (hy : y ∈ d.inside b) :
    d.distance b y = d.q b + d.distance (f.mate b) y := by
  rw [← l.bt_dist hb]
  apply d.path
  intro h hh he
  have hn : b ≠ h := by
    rintro rfl; exact l.out b hb (he.mpr hy)
  simpa only [l.tip_iff hh hb, hn, false_or] using he

theorem outer_tip (hb : b ∈ d.cuts) (hx : x ∉ d.inside b) :
    d.distance x (f.mate b) = d.distance x b + d.q b :=
  (l.bud_path hb hx (l.tip hb)).trans (by rw [l.bt_dist hb])

end Lam

end LDMI
