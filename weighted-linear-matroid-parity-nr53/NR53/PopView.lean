import NR53.LowerView
import NR53.OffsetEntry
import NR53.PeelForm

/-! Unsealing the active groups. The current matrix is exactly
the one used by the clock, including any nontight entries. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}

section

theorem home_iff (R : Hubs D H) (i k) : Wedge.home R i = Wedge.home R k ↔ R.ofAxis i = R.ofAxis k :=
  ⟨fun b => by simpa only [Wedge.home,R.own] using congrArg R.ofAxis b,congrArg R.hub⟩

namespace Released
variable (z : Peel R s p h P o)
include z

theorem off (i k : Fin n) (m : Wedge.home R i ≠ Wedge.home R k) :
    z.mat i k = z.L (axis F i) ⬝ᵥ D.B *ᵥ z.L (axis F k) := by
  rw [z.mat_at,Peel.L,offset_entry,Peel.K,Matrix.of_apply,ite_eq_right
    (mt (home_iff R i k).mpr m),zero_add]

theorem same (r : NoInside R D.B) (i k : Fin n) (m : R.ofAxis i = R.ofAxis k) :
    z.mat i k = (z.d (R.ofAxis i)).K i k := by
  rw [z.mat_at,Peel.K,Matrix.of_apply,ite_eq_left m]
  simp only [Wedge.home,r i k m,r i (R.hub _) (m.trans (R.own _).symm),
    r (R.hub _) k ((R.own _).trans m),r (R.hub _) (R.hub _)
      ((R.own _).trans (m.trans (R.own _).symm)),mul_zero,add_zero]

theorem kept (y : ¬o (R.ofAxis i)) :
    z.pin i = Wedge.home R i ∧ z.L (axis F i) = axis F i ∧ Pile.Same (h i) (z.pile i) := by
  simp [Peel.pin,Peel.L,offset_axis,Peel.coeff,Peel.pile,(z.valid _).stays y,still,y,
    Pile.Same.refl]

theorem whole (w : o (R.ofAxis j)) (y : Wedge.home R j = j) :
    (z.d (R.ofAxis j)).Points h {i | Wedge.home R i = j} ∧
      (z.d (R.ofAxis j)).Inside s j {i | Wedge.home R i = j} (P (R.ofAxis j)) := by
  have q := (z.valid _).popped w
  have a := And.intro q.points q.info
  have r : R.hub (R.ofAxis j) = j := y
  rw [by_hub,r] at a
  exact a

end Released

end

/-! Restoration of actual axes on every pop. -/
namespace Released
variable (z : Peel R s p h P o)

include z

theorem real_view (q : View A root h (Wedge.home R) D.B u) (r : NoInside R D.B) :
    ∃ v, View A root z.pile (Wedge.home z.hubs) z.mat v := by
  change ∃ v, View A root z.pile z.pin z.mat v
  have parent (i) : Wedge.home R (z.pin i) = Wedge.home R i := congrArg R.hub (z.parent i)
  refine q.descend z.fixed parent ?_ (off z)
  intro j y
  have part (i) (e : Wedge.home R i = j) : R.ofAxis i = R.ofAxis j :=
    (home_iff _ _ _).mp (e.trans y.symm)
  by_cases w : o (R.ofAxis j)
  · obtain ⟨m,a⟩ := whole z w y
    apply (q.trees j y).lower m a
    · intro i e
      rw [Peel.pin,part i e]
    · intro k e b
      have x := z.child ⟨k,b⟩
      simp only [Peel.name,Subtype.mk.injEq,part k e] at x
      exact x
    · intro i e
      rw [← part i e]; exact z.past i
    · intro i e
      change Wedge.home R i = j at e
      rw [Peel.L,offset_axis,Plate.axis_at,e,Peel.coeff,part i e]
    · intro i e k f
      rw [same z r i k ((part i e).trans (part k f).symm),part i e]
  have g (i) (e : Wedge.home R i = j) := kept z (i := i) (by rwa [part i e])
  refine ⟨u,q.same_lower y ?_ (fun i u => (g i u).2.1) (fun i u => (g i u).2.2)⟩
  intro i
  constructor
  · intro l
    exact (parent i).symm.trans ((congrArg (Wedge.home R) l).trans y)
  intro l
  exact (g i l).1.trans l

end Released

end NR53.Phys
